"""Map the local NAC strips approximately and refine alignment using stable terrain."""
import argparse
import json
from pathlib import Path
import re
from xml.etree import ElementTree as ET

import cv2
import numpy as np

TARGET=(-9.7,-10.3)
BEFORE="M185947993RC.IMG"
AFTER=("M1402336478RC.IMG","M1489079523RC.IMG","M1300154425RC.IMG")
OTHER_BEFORE="M183589114LC.IMG"
MOON_RADIUS_M=1737400.
PIXEL_M=1.


def inspect_image(root,name):
    path=root/name
    tree=ET.parse(root/(name[:-4].lower()+".xml"))
    e=next(node for node in tree.iter() if node.tag.endswith("}Array_2D_Image"))
    attrs={node.tag.split("}")[-1]:node.text for node in e.iter()}
    dimensions={}
    for node in e.iter():
        if node.tag.endswith("}Axis_Array"):
            values={c.tag.split("}")[-1]: c.text for c in node}
            dimensions[values["axis_name"]]=int(values["elements"])
    h,w=dimensions["Line"],dimensions["Sample"]
    offset=int(attrs["offset"])
    if attrs["data_type"]!="SignedLSB2" or path.stat().st_size!=offset+2*h*w:
        raise ValueError(f"Inconsistent raster layout for {name}")
    raw=np.memmap(path,mode="r",dtype="<i2",offset=offset,shape=(h,w))
    return raw, (float(attrs.get("scaling_factor","1")),float(attrs.get("value_offset","0")))


def local_points(lon_lat, target=TARGET):
    factor=np.pi/180*MOON_RADIUS_M
    return (np.asarray(lon_lat)-target)*[factor*np.cos(np.radians(target[1])),factor]


def remap(root, row, xx, yy, target=TARGET):
    raw,cal=inspect_image(root,row["Product_name"])
    h,w=raw.shape
    nums=np.array([float(s) for s in re.findall(r"-?[\d.]+",row["Footprint_C0_geometry"])])
    points=local_points(nums.reshape(-1,2)[:4], target).astype("float32")
    # Archive polygon runs from upper right down the right edge.
    source=np.array([[w-1,0],[w-1,h-1],[0,h-1],[0,0]],dtype="float32")
    transform=cv2.getPerspectiveTransform(points,source)
    ax,ay,scale=[transform[i,0]*xx+transform[i,1]*yy+transform[i,2] for i in range(3)]
    sx=(ax/scale).astype("float32")
    sy=(ay/scale).astype("float32")
    xmin,xmax=max(0,int(np.floor(sx.min()))-2),min(w,int(np.ceil(sx.max()))+3)
    ymin,ymax=max(0,int(np.floor(sy.min()))-2),min(h,int(np.ceil(sy.max()))+3)
    if xmax<=xmin or ymax<=ymin:
        raise ValueError("Empty approximate footprint")
    cut=np.asarray(raw[ymin:ymax,xmin:xmax],dtype="float32")*cal[0]+cal[1]
    return cv2.remap(cut,sx-xmin,sy-ymin,cv2.INTER_LINEAR,borderMode=cv2.BORDER_CONSTANT,borderValue=float("nan"))


def feature_image(img):
    valid=np.isfinite(img)
    floor,cap=np.nanpercentile(img,[1,99.5])
    out=np.zeros(img.shape,"uint8")
    out[valid]=np.round(255*np.clip((img[valid]-floor)/(cap-floor),0,1)).astype("uint8")
    return cv2.createCLAHE(clipLimit=2,tileGridSize=(10,10)).apply(out),valid.astype("uint8")


def match(a,b):
    A,am=feature_image(a)
    B,bm=feature_image(b)
    detector=cv2.SIFT_create(nfeatures=16000,contrastThreshold=.014)
    pa,da=detector.detectAndCompute(A,am)
    pb,db=detector.detectAndCompute(B,bm)
    if da is None or db is None:
        return None
    bf=cv2.BFMatcher()
    forward={x.queryIdx:x.trainIdx for x,y in bf.knnMatch(db,da,k=2) if x.distance < .78*y.distance}
    back={x.queryIdx:x.trainIdx for x,y in bf.knnMatch(da,db,k=2) if x.distance < .78*y.distance}
    pairs=[(p,q) for p,q in forward.items() if back.get(q)==p]
    src=np.float32([pb[i].pt for i,j in pairs])
    dst=np.float32([pa[j].pt for i,j in pairs])
    if len(pairs)<20:
        return None
    cv2.setRNGSeed(20261202)
    homography,good=cv2.findHomography(src,dst,cv2.USAC_MAGSAC,2.5,maxIters=20000,confidence=.999)
    if good is None or good.sum()<20:
        return None
    choose=good.ravel().astype(bool)
    projected=cv2.perspectiveTransform(src[choose,None,:],homography)[:,0,:]
    residual=np.linalg.norm(projected-dst[choose],axis=1)
    return homography, {"reciprocal_features":len(pairs),"inliers":int(choose.sum()),
                        "inlier_median_pixel":float(np.median(residual)),
                        "inlier_coverage_pixels":np.ptp(dst[choose],axis=0).tolist()}


def main(root, output, footprints, additional_before):
    raw=json.loads(footprints.read_bytes())["ODEResults"]["Products"]["Product"]
    rows={r["Product_name"]:r for r in raw}
    x=np.arange(-1200,1201,PIXEL_M,dtype="float32")
    y=np.arange(1800,-1801,-PIXEL_M,dtype="float32")
    xx,yy=np.meshgrid(x,y)
    base=remap(root,rows[BEFORE],xx,yy)
    result={}
    aligned={}
    products=AFTER+(OTHER_BEFORE,) if additional_before else AFTER
    for file in products:
        image=remap(root,rows[file],xx,yy)
        answer=match(base,image)
        if answer is None:
            print(file,"unregistered",flush=True)
            continue
        transform,measure=answer
        dst=cv2.warpPerspective(image,transform,base.shape[::-1],flags=cv2.INTER_LINEAR,
                                borderMode=cv2.BORDER_CONSTANT,borderValue=float("nan"))
        valid=np.isfinite(base)&np.isfinite(dst)
        measure["aligned_usable_pixels"]=int(valid.sum())
        measure["matrix"]=transform.tolist()
        result[file]=measure
        aligned[file[:-4]]=dst
        print(file,measure,flush=True)
    np.savez_compressed(output.with_suffix(".npz"),before=base,**aligned)
    output.write_text(json.dumps({"target_longitude_latitude":TARGET,"pixel_m":PIXEL_M,
                       "before":BEFORE,"alignment":result},indent=2,sort_keys=True)+"\n",encoding="utf8")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--footprints",type=Path,default=Path(__file__).with_name("neliota-002-ode.json"))
    parser.add_argument("--additional-before",action="store_true")
    a=parser.parse_args()
    main(a.root,a.output,a.footprints,a.additional_before)

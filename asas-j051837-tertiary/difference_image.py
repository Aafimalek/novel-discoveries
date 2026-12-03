"""Localize eclipses with per-event, per-pixel difference images."""
import json
from pathlib import Path
from astropy.io import fits
from astropy.wcs import WCS
from astropy.coordinates import SkyCoord
from astropy import units as u
import numpy as np
from scipy.optimize import least_squares
from scipy.special import erf

ROOT=Path(__file__).resolve().parent

def data(path):
    with fits.open(path) as h:
        q=h[1].data
        t=np.asanyarray(q["TIME"],dtype=float)
        y=np.asanyarray(q["FLUX"],dtype=float)
        keep=np.isfinite(t)&(q["QUALITY"]==0)
        head=h[0].header.copy()
        w=WCS(h[2].header)
    return t[keep],y[keep],head,w

def measure_images(t,y,period,epoch,duration):
    n=np.rint((t-epoch)/period).astype(int)
    hours=t-epoch-n*period
    images=[]
    references=[]
    for j in np.unique(n):
        group=(n==j) & (np.abs(hours)<min(duration*3.,period*.225))
        dt,img=hours[group],y[group]
        inside=(np.abs(dt)<duration*.315)
        outside=(np.abs(dt)>.72*duration)
        if inside.sum()<12 or outside.sum()<32 or min(sum(dt[outside]<0),sum(dt[outside]>0))<12:continue
        fit=np.column_stack((np.ones(len(dt)),dt/duration,(dt/duration)**2))
        beta=np.linalg.lstsq(fit[outside],img[outside].reshape(sum(outside),-1),rcond=None)[0]
        prediction=(fit[inside]@beta).reshape(img[inside].shape)
        references.append(beta[0].reshape(img.shape[1:]))
        images.append(np.mean(prediction-img[inside],axis=0))
    return np.array(images),np.array(references)

def centroid(stamp,sigma,near=None):
    yy,xx=np.indices(stamp.shape,dtype=float)
    cen=np.unravel_index(np.argmax(stamp),stamp.shape)
    if near is None:near=(cen[1],cen[0])
    x,y=near
    region=(abs(xx-x)<2.6)&(abs(yy-y)<2.6)
    X,Y=xx[region],yy[region]
    z=stamp[region]
    e=sigma[region]
    floor=max(np.nanmax(e)*.06,1e-4)
    e=np.fmax(e,floor)
    def model(theta):
        a,xc,yc,sx,sy,bg=theta
        gx=.5*(erf((X+.5-xc)/(np.sqrt(2)*sx))-erf((X-.5-xc)/(np.sqrt(2)*sx)))
        gy=.5*(erf((Y+.5-yc)/(np.sqrt(2)*sy))-erf((Y-.5-yc)/(np.sqrt(2)*sy)))
        return a*gx*gy+bg
    opt=least_squares(lambda par:(z-model(par))/e,[max(np.max(z)*3,1.),x,y,.65,.65,0.],
                      bounds=([0.,x-1.7,y-1.7,.3,.3,-np.inf],[np.inf,x+1.7,y+1.7,1.8,1.8,np.inf]))
    return opt.x[1:3]

def localize(path,period,epoch,duration):
    t,y,head,w=data(path)
    origin=np.asarray(w.world_to_pixel_values(head["RA_OBJ"],head["DEC_OBJ"]),float)
    images,references=measure_images(t,y,period,epoch,duration)
    if len(images)<2:return
    stamp=np.mean(images,axis=0)
    sigma=np.std(images,axis=0,ddof=1)/np.sqrt(len(images))
    xy_ref=centroid(np.median(references,axis=0),np.ones_like(stamp),origin)
    xy=centroid(stamp,sigma)
    ref=w.pixel_to_world(*xy_ref)
    point=w.pixel_to_world(*xy)
    delta=ref.spherical_offsets_to(point)
    return {"sector":head["SECTOR"],"events":len(images),
            "reference_pixel":xy_ref.tolist(),"target_header_pixel":origin.tolist(),"dip_pixel":xy.tolist(),
            "shift_arcsec":[q.to_value(u.arcsec) for q in delta],"sep_arcsec":ref.separation(point).arcsec,
            "reference_ra":ref.ra.deg,"reference_dec":ref.dec.deg,"dip_ra":point.ra.deg,"dip_dec":point.dec.deg,
            "central_difference":float(stamp.max()),"central_error":float(sigma[np.unravel_index(stamp.argmax(),stamp.shape)])}

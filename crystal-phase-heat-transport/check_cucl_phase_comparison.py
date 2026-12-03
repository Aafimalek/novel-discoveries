"""Check the CuCl tensor arithmetic, phase provenance, and mesh-to-mesh differences."""
import argparse
import json
from math import fsum,isclose,isfinite
from pathlib import Path


def read(path):
    return json.loads(path.read_bytes())


def tensor_entries(coarse,fine,phase):
    for bundle in (coarse,fine):
        assert bundle["phase"]==phase and bundle["temperature_K"]==300
        assert bundle["phono3py"]=="4.13.0" and bundle["nac"]
        assert bundle["input_sha256"]==coarse["input_sha256"]
    assert len(coarse["results"])==6 and len(fine["results"])==1
    result={}
    for row in coarse["results"]+fine["results"]:
        values=row["kappa_w_mk_xx_yy_zz_yz_xz_xy"]
        avg=fsum(values[:3])/3
        assert len(values)==6 and all(isfinite(v) for v in values)
        assert isclose(avg,row["trace_mean_w_mk"],rel_tol=1e-12)
        assert isclose(values[0],values[1],rel_tol=1e-9)
        if phase=="zincblende":
            assert isclose(values[0],values[2],rel_tol=1e-9)
        assert max(abs(x) for x in values[3:])<1e-10
        key=(row["mesh"][0],row["natural_isotope_scattering"])
        assert key not in result
        result[key]={"mesh":row["mesh"],"trace_mean":avg,"in_plane":values[0],"c_axis":values[2]}
    return result


def main(args):
    z=tensor_entries(read(args.zincblende),read(args.zincblende_fine),"zincblende")
    w=tensor_entries(read(args.wurtzite),read(args.wurtzite_fine),"wurtzite")
    assert z.keys()==w.keys()
    rows=[]
    for key in sorted(z):
        zm,wm=z[key],w[key]
        rows.append({"nominal_mesh_tier":key[0],"natural_isotopes":key[1],"zincblende":zm,"wurtzite":wm,
                     "wurtzite_over_zincblende_mean":wm["trace_mean"]/zm["trace_mean"],
                     "wurtzite_over_zincblende_c_axis":wm["c_axis"]/zm["c_axis"]})
    prev=(17,True)
    newest=(21,True)
    old_axial=w[prev]["c_axis"]/z[prev]["trace_mean"]
    new_axial=w[newest]["c_axis"]/z[newest]["trace_mean"]
    high_average=z[newest]["trace_mean"]/w[newest]["trace_mean"]
    assert 1.14<old_axial<1.16 and 1.012<new_axial<1.015
    assert 1.29<high_average<1.31
    output={"results":rows,"relative_change_from_17_to_21_with_isotopes":{
        "zincblende_mean":z[newest]["trace_mean"]/z[prev]["trace_mean"]-1,
        "wurtzite_mean":w[newest]["trace_mean"]/w[prev]["trace_mean"]-1,
        "wurtzite_c_axis":w[newest]["c_axis"]/w[prev]["c_axis"]-1}}
    provenance=read(args.higher_order_audit)
    assert len(provenance["cells"])==2 and all(c["space_group"]==216 for c in provenance["cells"].values())
    output["higher_order_archive_structure_count"]=len(provenance["cells"])
    if args.output:
        args.output.write_text(json.dumps(output,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(f"Verified {len(rows)} matched CuCl calculation settings and two higher-order zincblende input cells.")
    print(f"Finest natural-isotope mean {z[newest]['trace_mean']:.4f} (zincblende), {w[newest]['trace_mean']:.4f} "
          f"(wurtzite), wurtzite c-axis {w[newest]['c_axis']:.4f} W/(m K).")
    print(f"Wurtzite c-axis advantage on refining the mesh: {old_axial-1:.1%} -> {new_axial-1:.1%}.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("zincblende","wurtzite","zincblende_fine","wurtzite_fine","higher_order_audit"):
        p.add_argument(name,type=Path)
    p.add_argument("--output",type=Path)
    main(p.parse_args())

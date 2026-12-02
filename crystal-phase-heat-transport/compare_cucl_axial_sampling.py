"""Compare CuCl conductivity at fixed in-plane mesh with different c-axis sampling."""
import argparse
import json
from math import fsum, isclose
from pathlib import Path


def read(path):
    return json.loads(path.read_bytes())


def entry(bundle, mesh):
    assert bundle["temperature_K"] == 300 and bundle["nac"]
    row, = [r for r in bundle["results"] if r["mesh"] == mesh and r["natural_isotope_scattering"]]
    tensor = row["kappa_w_mk_xx_yy_zz_yz_xz_xy"]
    mean = fsum(tensor[:3])/3
    assert isclose(mean, row["trace_mean_w_mk"], rel_tol=1e-12)
    assert isclose(tensor[0], tensor[1], rel_tol=1e-10)
    return {"mesh":mesh,"trace_mean_w_mk":mean,"c_axis_w_mk":tensor[2]}


def compare(a):
    z,w,rep,alt = (read(path) for path in (a.zincblende,a.wurtzite,a.repeat,a.thick))
    assert z["phase"] == "zincblende" and all(x["phase"] == "wurtzite" for x in (w,rep,alt))
    assert w["input_sha256"] == rep["input_sha256"] == alt["input_sha256"]
    assert rep["backend"] == alt["backend"] == "Rust"
    cubic = entry(z,[17,17,17])
    base = entry(w,[17,17,10])
    repeated = entry(rep,[17,17,10])
    thick = entry(alt,[17,17,12])
    for row in (base,repeated,thick):
        row["c_axis_excess_over_cubic_fraction"] = row["c_axis_w_mk"]/cubic["trace_mean_w_mk"]-1
    repeat_delta = repeated["c_axis_w_mk"]/base["c_axis_w_mk"]-1
    axial_delta = thick["c_axis_w_mk"]/repeated["c_axis_w_mk"]-1
    assert abs(repeat_delta) < .001
    assert .105 < axial_delta < .113
    result = {"zincblende_reference":cubic,"paired_run_wurtzite":base,
              "natural_isotope_only_repeat":repeated,"more_c_axis_points":thick,
              "relative_repeat_difference_c_axis":repeat_delta,
              "relative_change_c_axis_when_10_to_12":axial_delta}
    if a.output:
        a.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(f"Original 17x17x10 natural isotope c-axis {base['c_axis_w_mk']:.5f} W/(m K).")
    print(f"Repeated 17x17x10 c-axis {repeated['c_axis_w_mk']:.5f} W/(m K) ({repeat_delta:+.2%}).")
    print(f"17x17x12 c-axis {thick['c_axis_w_mk']:.5f} W/(m K) ({axial_delta:+.2%} versus the repeat).")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("zincblende","wurtzite","repeat","thick"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--output",type=Path)
    compare(parser.parse_args())

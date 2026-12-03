"""Compare velocity--Gaia fits with a Hipparcos-era proper-motion contrast."""
import argparse
import csv
import json
from pathlib import Path

from astropy.time import Time
import numpy as np

from verify_joint import geometric_model, ROOT, PARALLAX, PC_METRES, SEC_YEAR


def read_hgca(path):
    lines = path.read_text().splitlines()
    columns = next(line for line in lines if line.startswith("recno\t"))
    row, = [line for line in lines if line.split("\t")[1:2] == [" 62534"]]
    data = next(csv.DictReader([columns, row], delimiter="\t"))
    if int(data["Gaia"]) != 5855730584310531200:
        raise ValueError("HGCA source identity mismatch")
    return data


def compare(results, path):
    data = read_hgca(path)
    def values(group, prefix="pm"):
        return np.array([float(data[prefix+coord+group]) for coord in ("RA", "DE")])

    def covariance(group):
        sigma = values(group, "e_pm")
        rho = float(data["pmRApmDE"+group])
        return np.outer(sigma, sigma)*np.array([[1, rho], [rho, 1]])

    observed = values("hip")-values("hg")
    covariance_matrix = covariance("hip")+covariance("hg")
    # Use the already calibrated HGCA proper motions.
    h_year = values("hip", "Epoch")
    g_year = values("gaia", "Epoch")
    h = Time(h_year, format="jyear", scale="tcb").tdb.jd
    g = Time(g_year, format="jyear", scale="tcb").tdb.jd
    baseline = g_year-h_year
    perspective = float(data["RV"])*1000*SEC_YEAR/(1000/PARALLAX*PC_METRES)*values("hg")*baseline

    def one(solution):
        def position(t):
            return sum(k*geometric_model(p, t, np.eye(2)) for k, p in
                       zip(solution["signed_amplitude_m_s"], np.array(solution["parameter_vector"]).reshape(2, 6),
                           strict=True))
        # Finite difference of the same projected orbit, at effective Hipparcos epochs.
        proper = (position(h+.25)-position(h-.25))*365.25/.5
        chord = (position(g)-position(h))/baseline
        expected = proper-chord+perspective
        residual = observed-expected
        chi2 = residual@np.linalg.solve(covariance_matrix, residual)
        return {"period_years": solution["components"][1]["period_years"],
                "prediction_mas_yr": expected.tolist(), "chi2": float(chi2)}

    return {"observed_east_north_mas_yr": observed.tolist(), "covariance": covariance_matrix.tolist(),
            "best_joint": one(results["joint"]), "profile": [one(result) for result in results["profile"]]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT/"data/joint-rv/hgca-check.json")
    args = parser.parse_args()
    results = json.loads((ROOT/"data/joint-orbit.json").read_text(encoding="ascii"))
    result = compare(results, ROOT/"data/joint-rv/raw/hgca.tsv")
    args.output.write_text(json.dumps(result, sort_keys=True, indent=2)+"\n", encoding="ascii", newline="\n")
    print("Independent Hipparcos contrast", result["observed_east_north_mas_yr"], result["best_joint"])

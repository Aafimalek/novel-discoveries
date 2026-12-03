"""Verify the reported astrometry, orbit comparisons, and integration sensitivity."""
import argparse
from datetime import datetime
import json
from math import hypot
from pathlib import Path


def read(path):
    return json.loads(path.read_bytes())


def main(args):
    mpc=read(args.catalog)[0]["ADES_DF"]
    sep=read(args.september)
    fit=read(args.comparison)
    fine=read(args.fine)
    weight=read(args.weights)
    conservative=read(args.conservative)
    times=sorted(datetime.fromisoformat(row["obstime"]) for row in mpc)
    days=(times[0]-datetime.fromisoformat(sep["obstime"])).total_seconds()/86400
    arc=(times[-1]-times[0]).total_seconds()/86400
    assert len(mpc)==fit["n_catalog"]==21 and 332.15<days<332.17 and 716.02<arc<716.04
    assert sep["plate_reference_count"]>=25 and sep["plate_loo_rms_arcsec_per_coordinate"]<.07
    assert sep["quality_mask_flags_in_five_pixel_radius"]=={"0":81}
    assert 3.45<sep["fitted_snr"]<3.7 and 2.45<sep["forced_snr"]<2.7
    assert abs(sep["reference_snr"])<1.1 and sep["expected_reference_snr_for_stationary_source"]>4
    key0,key1="catalog_only","catalog_plus_september"
    for key,n in ((key0,21),(key1,22)):
        row=fit[key]
        assert len(row["residuals"])==n and row["dof"]==2*n-6 and row["rms_arcsec_per_coordinate"]<.065
        assert abs(row["elements"]["semimajor_au"]-fine[key]["elements"]["semimajor_au"])<5e-5
        assert abs(row["archive_predictions"][-1]["principal_sigma_arcsec"][-1]-
                   fine[key]["archive_predictions"][-1]["principal_sigma_arcsec"][-1])<0.002
    a,b=fit[key0],fit[key1]
    delta=b["chi_square"]-a["chi_square"]
    assert .9<delta<1.03
    start=a["archive_predictions"][0]
    end=b["archive_predictions"][0]
    oc=hypot(*start["observed_minus_predicted_arcsec_xy"])
    plus=hypot(*end["observed_minus_predicted_arcsec_xy"])
    assert .395<oc<.410 and .11<plus<.13 and .95<start["predictive_distance_sigma"]<1.05
    for obj in (fit, fine, weight):
        base,added=(obj[key] for key in (key0,key1))
        assert added["elements_sigma"]["semimajor_au"]<base["elements_sigma"]["semimajor_au"]*.55
        assert added["archive_predictions"][-1]["principal_sigma_arcsec"][-1] < (
            base["archive_predictions"][-1]["principal_sigma_arcsec"][-1]*.6)
    base,added=(conservative[key] for key in (key0,key1))
    assert conservative["september_error_override_arcsec"]==.4
    semimajor=added["elements_sigma"]["semimajor_au"]/base["elements_sigma"]["semimajor_au"]
    sky=added["archive_predictions"][-1]["principal_sigma_arcsec"][-1]/base["archive_predictions"][-1]["principal_sigma_arcsec"][-1]
    assert .71<semimajor<.75 and .72<sky<.77
    print(f"Verified 21/22-point orbit fits. September offset {oc:.3f} -> {plus:.3f} arcsec. Delta chi-square {delta:.3f}.")
    print(f"Verified {sep['plate_reference_count']}-star plate, unflagged pixels and {days:.2f}-day potential arc extension.")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("catalog","september","comparison","fine","weights","conservative"):
        cli.add_argument(name,type=Path)
    main(cli.parse_args())

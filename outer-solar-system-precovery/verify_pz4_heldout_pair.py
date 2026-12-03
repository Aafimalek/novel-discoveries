"""Independently recompute the paired offset ranks and confirm archived inputs."""
from hashlib import sha256
import json
from math import hypot, isclose
from pathlib import Path
from statistics import median


ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "archive-2019"


def read(path):
    return json.loads(path.read_bytes())


def main():
    result = read(ARCHIVE / "pz4-two-withheld-epochs.json")
    orbit = ARCHIVE / "decam-2019-orbit-crosscheck.json"
    assert result["orbit_sha256"] == sha256(orbit.read_bytes()).hexdigest()
    holdout = read(orbit)["leave_each_2019_night_out"]["2019-10-01T00:59:05.442Z"]
    pinned = {row["file"]: row["sha256"] for folder in (ROOT, ROOT / "orbit-inputs", ARCHIVE)
              for row in read(folder / "pz4-fits-inputs.json")}
    trace = []
    offsets = result["offset_arcsec"]
    assert offsets[0] == [0, 0] and len(offsets) == 827
    assert len({tuple(offset) for offset in offsets}) == len(offsets)
    assert all(x % 2 == 0 and y % 2 == 0 and 6 <= hypot(x, y) <= 34 for x, y in offsets[1:])
    for epoch, key in zip(result["epochs"], ("withheld_2019", "withheld_september"), strict=True):
        assert epoch["fixed_ra_dec_deg"] == holdout[key]["prediction_ra_dec_deg"]
        assert epoch["time"] == holdout[key]["obstime"]
        assert len(epoch["sha256"]) == 3
        assert all(pinned[f] == digest for f, digest in epoch["sha256"].items())
        values = epoch["fluxes"]
        assert len(values) == len(offsets)
        center = median(values[1:])
        scale = 1.4826 * median(abs(x - center) for x in values[1:])
        independently_scaled = [(x - center) / scale for x in values]
        assert all(isclose(one, two, abs_tol=1e-12)
                   for one, two in zip(epoch["scores"], independently_scaled, strict=True))
        trace.append(independently_scaled)
    scores = [sum(pair) / 2 for pair in zip(*trace, strict=True)]
    assert isclose(scores[0], result["joint_target_score"], abs_tol=1e-12)
    assert isclose(max(scores[1:]), result["max_joint_control_score"], abs_tol=1e-12)
    assert sum(score >= scores[0] for score in scores[1:]) == result["controls_at_or_above_target"] == 15
    paired = sum(first >= trace[0][0] and second >= trace[1][0]
                 for first, second in zip(trace[0][1:], trace[1][1:], strict=True))
    assert paired == result["controls_at_or_above_both_target_scores"] == 0
    print("Verified both fixed positions and 826 offset pairs: 15 as high on average, 0 as high in both exposures")


if __name__ == "__main__":
    main()

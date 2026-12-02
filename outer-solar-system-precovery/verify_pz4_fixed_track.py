"""Recompute the recorded per-night trajectory ranks without astronomy dependencies."""
import argparse
import json
from pathlib import Path
from statistics import mean


def main(path):
    data = json.loads(path.read_bytes())
    grid = data["common_sky_offsets_east_north_arcsec"]
    assert len(grid) == 81 and grid[0] == [0., 0.]
    assert len(data["exposures"]) == 7 and len(data["night_scores"]) == 6
    counts = {key: len(value["epochs"]) for key,value in data["combined"].items()}
    assert counts == {"september_only": 1, "later_nights": 5, "all_nights": 6}
    for name,summary in data["combined"].items():
        vectors = [data["night_scores"][date] for date in summary["epochs"]]
        assert all(len(v) == len(grid) for v in vectors)
        combined = [mean(values) for values in zip(*vectors)]
        assert abs(combined[0]-summary["target_score"]) < 1e-12
        assert abs(max(combined[1:])-summary["control_max"]) < 1e-12
        rank = sum(x >= combined[0] for x in combined[1:])
        assert rank == 0 == summary["controls_at_or_above_target"]
        assert summary["control_count"] == len(grid)-1
        print(f"{name}: target {combined[0]:.3f}, strongest control {max(combined[1:]):.3f}, "
              f"{rank}/{len(grid)-1} surrounding controls as high as target.")
    later = data["combined"]["later_nights"]["epochs"]
    for omit in later:
        remaining = [data["night_scores"][date] for date in later if date != omit]
        combined = [mean(values) for values in zip(*remaining)]
        assert combined[0] > max(combined[1:]), omit
    print("The later track ranks first after leaving out any one of the five nights.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    main(parser.parse_args().results)

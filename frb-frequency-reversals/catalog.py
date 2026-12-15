"""Replay the CHIME endpoint counts using only the Python standard library."""
import csv
import hashlib
import itertools
import math
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass, asdict
from fractions import Fraction
from pathlib import Path

CHIME = "https://assets.chime-frb.ca/catalogs/catalog2/releases/20251231/data/chimefrbcat2.csv"
NRT = "https://zenodo.org/records/13889738/files/NRT_bursts_with_corrected_drift.csv?download=1"
CADC = "https://www.canfar.net/storage/vault/file/AstroDataCitationDOI/CISTI.CANFAR/25.0066/data/dynamic_spectra/data/"
FAV = "FRB20220912A"


@dataclass(frozen=True)
class Pair:
    event: str
    source: str
    components: int
    first_mhz: float
    last_mhz: float
    gap_ms: float
    curvature: float
    dm_error: float
    scattering_s: float
    snr: float
    edge: bool
    excluded: bool

    @property
    def shift(self):
        return self.last_mhz - self.first_mhz

    @property
    def dm_flip(self):
        # Change in DM needed for zero arrival gap between endpoint peaks.
        inverse = self.last_mhz**-2 - self.first_mhz**-2
        return self.gap_ms / (4.149377593360996e6 * inverse) if inverse else math.inf


def load(path):
    rows = defaultdict(list)
    with path.open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            rows[row["tns_name"]].append(row)
    assert len(rows) == 4539
    for name, e in sorted(rows.items()):
        if len(e) == 1:
            continue
        e.sort(key=lambda x: float(x["mjd_400"]))
        x, y = e[0], e[-1]
        assert len({r["event_id"] for r in e}) == len({r["repeater_name"] for r in e}) == 1
        p, q = float(x["peak_freq"]), float(y["peak_freq"])
        gap = (float(y["mjd_400"]) - float(x["mjd_400"])) * 86400000
        curv = min(-float(x["sp_run"]), -float(y["sp_run"]))
        assert gap > 0 and all(math.isfinite(z) for z in [p, q, curv])
        yield Pair(name, x["repeater_name"], len(e), p, q, gap, curv,
                   float(x["dm_fitb_err"]), float(x["scat_time"]), float(x["snr_fitb"]),
                   min(p, q) <= 400.21 or max(p, q) >= 799.99,
                   any(int(r[k]) for r in e for k in ("sidelobe_flag", "excluded_flag")))


def subset(pairs, cut=100):
    return [p for p in pairs if p.source and not p.excluded and p.curvature >= cut]


def count(pairs):
    return (len(pairs), len(set(p.source or p.event for p in pairs)),
            sum(p.shift > 0 for p in pairs), sum(p.shift < 0 for p in pairs))


def spectral_sample(pairs):
    return [p for p in pairs if p.source and not p.excluded
            and (p.source == FAV or p.curvature >= 100)]


def concentration(pairs, stratify):
    """Chance that all upward labels fall on any one source, given counts per bin."""
    bins = defaultdict(list)
    for p in pairs:
        if p.shift:
            bins[stratify(p)].append(p)
    assert any(p.shift > 0 for p in pairs)
    total = Fraction()
    for source in sorted({p.source for p in pairs}):
        prob = Fraction(1)
        for b in bins.values():
            k = sum(p.shift > 0 for p in b)
            n = sum(p.source == source for p in b)
            prob *= Fraction(math.comb(n, k), math.comb(len(b), k))
        total += prob
    return float(total)


def prefix(pairs):
    """Exact chance of at least the observed initial run of same-source rises."""
    rows = sorted((p for p in pairs if p.shift), key=lambda p: (-p.curvature, p.event))
    up = [p.source for p in rows if p.shift > 0]
    run = len(list(next(itertools.groupby(up))[1]))
    # Condition on the total number of rises. Choose the position of the
    # run-th rise, all previous rises at this source and the rest anywhere.
    seen = Counter()
    ways = 0
    for i, p in enumerate(rows):
        ways += math.comb(seen[p.source], run-1) * math.comb(len(rows)-i-1, len(up)-run)
        seen[p.source] += 1
    return run, ways / math.comb(len(rows), len(up))


def write_csv(path, rows):
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(root, out):
    out.mkdir(parents=True, exist_ok=True)
    pairs = list(load(root / "cat.csv"))
    assert len(pairs) == 340
    write_csv(out / "events.csv", [dict(asdict(p), shift_mhz=round(p.shift, 5),
              dm_flip=round(p.dm_flip, 4)) for p in pairs])
    full = subset(pairs, -math.inf)
    sharp = subset(pairs)
    focus = [p for p in sharp if p.source == FAV]
    rest = [p for p in sharp if p.source != FAV]
    print("events sources up down")
    for cut in [-math.inf, 25, 35, 50, 70, 90, 100, 110, 125, 150]:
        b = subset(pairs, cut)
        print(f"curvature >= {cut}:", *count(b), "target up/total",
              sum(p.source == FAV and p.shift > 0 for p in b),
              sum(p.source == FAV for p in b))
    for label, keep in [
        ("primary", lambda p: True), ("interior", lambda p: not p.edge),
        ("doublets", lambda p: p.components == 2),
        ("gap < 30 ms", lambda p: p.gap_ms < 30),
        ("gap >= 15 ms", lambda p: p.gap_ms >= 15),
        ("abs shift >= 20 MHz", lambda p: abs(p.shift) >= 20),
        ("scattering field zero", lambda p: p.scattering_s == 0),
        ("S/N >= 30", lambda p: p.snr >= 30)]:
        print(label, "target", *count(list(filter(keep, focus))),
              "others", *count(list(filter(keep, rest))))
    unfiltered = [p for p in pairs if p.source and p.curvature >= 100]
    print("including flags", *count(unfiltered), Counter(p.source for p in unfiltered if p.shift > 0))
    print("other events since 20220912", sum(p.event >= "FRB20220912" for p in rest))
    print("apparent singles", *count([p for p in pairs if not p.source and
                                      not p.excluded and p.curvature >= 100]))
    print("prefix", *prefix(full))
    for label, fn in [
        ("pooled", lambda p: 0),
        ("epoch", lambda p: p.event >= "FRB20220912"),
        ("delay", lambda p: (p.gap_ms >= 10, p.gap_ms >= 30)),
        ("delay and band", lambda p: (p.gap_ms >= 10, p.gap_ms >= 30,
                                      int((p.first_mhz+p.last_mhz)/200))),
        ("delay and doublet", lambda p: (p.gap_ms >= 10, p.gap_ms >= 30, p.components == 2))]:
        print("conditional", label, f"{concentration(sharp, fn):.8g}")
    ratio = min(abs(p.dm_flip)/p.dm_error for p in sharp if p.shift > 0)
    print("minimum |DM shift| / DM error among rises", round(ratio, 2))
    with (root / "nrt.csv").open(encoding="utf8") as file:
        rows = list(csv.DictReader(file))
        drift = [float(x["Drift (MHz ms^-1)"]) for x in rows if x["Drift (MHz ms^-1)"]]
        print("Nancay rows, fitted, positive, negative", len(rows), len(drift),
              sum(x > 0 for x in drift), sum(x < 0 for x in drift))
    assert count(focus) == (34, 1, 9, 25) and count(rest) == (56, 27, 0, 56)
    from speed import analyze
    analyze(pairs)
    print("PASS: 9 of 9 positive endpoint shifts from FRB20220912A")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))

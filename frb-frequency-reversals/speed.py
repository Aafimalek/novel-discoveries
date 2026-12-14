"""Within-source analysis. All thresholds are exploratory."""
import math
import statistics
from collections import defaultdict
from operator import attrgetter

FAV = "FRB20220912A"


def speed(p):
    return abs(p.shift / p.gap_ms)


def slow_tail(items):
    # Exact one-sided rank sum under exchangeability of rise labels.
    rows = sorted(items, key=speed)
    assert len(set(map(speed, rows))) == len(rows)
    k = sum(p.shift > 0 for p in rows)
    observed = sum(i for i, p in enumerate(rows, 1) if p.shift > 0)
    dp = [[0] * (observed + 1) for j in range(k+1)]
    dp[0][0] = 1
    for rank in range(1, len(rows)+1):
        for j in range(min(k, rank), 0, -1):
            for s in range(rank, observed+1):
                dp[j][s] += dp[j-1][s-rank]
    return sum(dp[k]) / math.comb(len(rows), k)


def report(rows):
    up, down = [[speed(p) for p in rows if (p.shift > 0) == sign] for sign in (True, False)]
    run = sum(v > max(up) for v in down)
    print(len(up), len(down), *(round(statistics.median(a), 4) for a in (up, down)),
          run, round(max(up), 5))


def analyze(pairs):
    all_target = [p for p in pairs if p.source == FAV]
    rows = [p for p in all_target if not p.excluded]
    assert len(rows) == 56 and all(p.shift != 0 for p in rows)
    days = defaultdict(list)
    for p in rows:
        days[p.event[:11]].append(p)
    print("FRB20220912A: up down |median up| |median down| fastest consecutive drops max up")
    for name, keep in [
        ("all", lambda p: True), ("doublets", lambda p: p.components == 2),
        ("interior", lambda p: not p.edge), ("abs shift >= 20 MHz", lambda p: abs(p.shift) >= 20),
        ("gap < 30 ms", lambda p: p.gap_ms < 30), ("5-60 ms", lambda p: 5 <= p.gap_ms <= 60),
        ("S/N >= 30", lambda p: p.snr >= 30), ("zero scattering", lambda p: p.scattering_s == 0),
        ("narrow", lambda p: p.curvature >= 100),
        ("2022", lambda p: p.event < "FRB20230101"),
        ("2023", lambda p: p.event >= "FRB20230101"),
        ("DM margin > 3", lambda p: abs(p.dm_flip) > 3*p.dm_error),
        ("DM margin > 10", lambda p: abs(p.dm_flip) > 10*p.dm_error)]:
        print(name, end=" ")
        report(list(filter(keep, rows)))
    print("including flags", end=" ")
    report(all_target)
    print("highest S/N per date", end=" ")
    strongest = [max(b, key=attrgetter("snr")) for b in days.values()]
    report(strongest)
    for label, data in [("full", rows), ("one per date", strongest)]:
        print(label, "exact slower-rise rank tail", f"{slow_tail(data):.8g}")
    least = min(rows, key=lambda p: abs(p.dm_flip)/p.dm_error)
    print("Smallest DM margin", least.event, round(abs(least.dm_flip)/least.dm_error, 3))
    fast = sorted(rows, key=speed, reverse=True)[:25]
    assert all(p.shift < 0 for p in fast)
    print("Fast subset dates", len({p.event[:11] for p in fast}))
    print("PASS: fastest 25 of 56 are all downward")

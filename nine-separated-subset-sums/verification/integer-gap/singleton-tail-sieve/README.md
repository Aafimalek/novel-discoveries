# Exact singleton-tail cuts for one nine-weight relaxation

For the fixed m=9 capacity duty and central orientation ID0,
a 1,679-row outer relaxation had an exact feasible integer vector.
The [sieve proof](SIEVE-PROOF.md) shows that vector cannot come from
six real weights: when all anonymous magnitudes are at most 312,
at most two can exceed 197, but this vector needs eight.

I then added all 24 necessary sieve cuts. The new 1,703-row
relaxation still has an exact feasible vector, independently
verified on all 560 variable bounds and all integer rows.
That vector is not a construction for nine separated weights.
No orientation, floor, or case has been excluded and the
Lean-verified bounds remain 149 to 161.

Reproduce with ordinary Python, without invoking a solver:

```sh
sha256sum -c SHA256SUMS
mkdir replay && tar -xzf singleton-sieve-replay.tar.gz -C replay
(cd replay/nine149-wide-singleton-sieve-static && python3 check.py)
(cd replay/nine149-wide-singleton-sieve-pilot && python3 build.py prepare && python3 build.py verify && python3 one.py check)
```

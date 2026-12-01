# Kernel refutations of the extracted Euler cores

The formal endpoint for C15 and C16 is
`Euler.Batch.C15.coreUnsat : Sat.Fmla.proof Euler.Batch.C15.core.cnf Sat.Clause.nil`
and the analogous statement for C16. The core definition uses the exact
ordered signed rows of the pinned DIMACS file. These are unconditional
refutations of the extracted cores. Excluding the corresponding diagrams
uses the separate geometry replay.

Fresh Windows builds finished all 7,116 and 8,374 learned additions,
respectively. Each terminal theorem audits to `propext`, `Classical.choice`
and `Quot.sound`. The replay logs state the actual terminal raw IDs and
the checksums of the checked objects. On the restored Linux toolchain,
the handoff's original driver also checked C15 through 384 in a clean
overlay. An independent C LRAT replay reconfirmed the three original
complete input certificates.

## Rebuild

Use Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
Python 3.11+, and the pinned Mathlib package build at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on `LEAN_PATH`. The official
x86-64 Linux archive has SHA-256
`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`.
Set `LEAN_BIN` to the absolute executable. Generate the numbered cores
and pure RUP inputs using the
[C14 continuation commands](../order17-lean-c14-archived-first627/CONTINUATION.md).

The pinned input packet includes all three original CNFs, their ordered
cores, the original C15/C16 RUP traces, and the negative-phase C17 trace.
Replaying these inputs can start from the checked packet:

```sh
sha256sum euler-c15-c17-pinned-inputs.tar.gz
mkdir /tmp/euler-c15-c17-inputs
tar -xzf euler-c15-c17-pinned-inputs.tar.gz -C /tmp/euler-c15-c17-inputs
(cd /tmp/euler-c15-c17-inputs && sha256sum -c SHA256SUMS)
for n in 15 16 17; do
  "$LRAT_CHECK" "/tmp/euler-c15-c17-inputs/c$n.core.cnf" "/tmp/euler-c15-c17-inputs/c$n.lrat" || exit $?
done
```

The packet SHA-256 is
`708d099e4f72a95d335f09e245b70bf715c75a4f3c74cc81a6b3d158dc528952`.
The extraction, each input hash, and all three independent checks are in
`pinned-inputs-replay.log`.

```sh
python3 replay-case.py 15 /tmp/c14-c17/c15.core.cnf \
  /tmp/c15-c17-rup/c15.lrat /tmp/c15-kernel --lean "$LEAN_BIN"
python3 replay-case.py 16 /tmp/c14-c17/c16.core.cnf \
  /tmp/c15-c17-rup/c16.lrat /tmp/c16-kernel --lean "$LEAN_BIN"
LEAN_PATH="/tmp/c15-kernel:/tmp/c16-kernel:$LEAN_PATH" "$LEAN_BIN" \
  -j1 -M2450 -DwarningAsError=true AuditC15C16.lean
```

An optional `--max-bands N` limits the number of proof bands. Rerun with
`--resume` and the same input and resource options to validate the staged
sources and reuse successfully checked object files. Each phase builds
with one Lean thread and a 2,450 MB memory limit. The default wall
limit is 180 seconds per unit.

The Lean driver caches each input clause proof below a named balanced
subtree. Within a learned-clause proof it binds each derived falsified
literal once. The kernel checks every generated declaration. Staging
replays deletion liveness, retains the ordered hint sequence for each
addition, and uses closed Lean theorem references for earlier clauses.
The Python output supplies terms and has no authority to introduce a
proof or an axiom into the result.

## Complete C17 kernel refutation (two independent routes)

`Euler.Batch.C17.coreUnsat : Sat.Fmla.proof Euler.Batch.C17.core.cnf Sat.Clause.nil`
is now kernel-checked for the exact ordered C17 core
(SHA-256 `4ba2a1c35f8a34a0a2d6669ea429ebb0bec6c735d113aca7a96213e476010e08`)
and the pinned negative-phase trace
(SHA-256 `f90890b83cf489bbfcc3d681cf072327bea22388441097ee40039503a189e531`).
Both routes audit to `propext`, `Classical.choice`, and `Quot.sound`. Neither
uses `sorry`, an added axiom, or a native/runtime verdict.

1. **Serial.** The resumed `replay-case.py ... --profile length-stable-negative
   --hints 160000 --cache-size 3072 --timeout 240 --resume` run checked all 32
   bands and `C17KernelTerminal`, covering all 31,451 additions through raw ID 51512.
   Every unit has exit 0. The receipts with exact commands and object hashes
   are in `c17-negative-complete.jsonl`. The per-band axiom lines are in
   `c17-negative-complete-audit.log`. The terminal object SHA-256 is
   `10d2a157d727762895ee3c9cae80f37fe8a9ce6f241f750204beba4e88d5da0b`.
2. **Join.** `stage-profile.py SERIAL JOIN --after-band 23 --reuse-local
   parallel-profile-after-six` transplanted the ten previously checked local
   objects (bands 24–32 and the terminal), after it checked every byte-identical module input and
   object receipt. `build-profile.sh ... link` then checked the bridge and ten
   links on top of checked serial band 23 (object SHA-256 `32901cd1…537f`).
   See `parallel-bands/join-after-23-*.{log,json,sha256}`. Each link took
   about 2 s and peaked at 2.43 GB RSS.

Lean 4.36.0 (`611c117b`, x86-64 Linux) and Mathlib `fc4f59e5` were used under WSL2, with `-j1 -M2450
-DwarningAsError=true`.

## Smaller C17 certificate for the same core

Reordering the clauses by length, with ties left in input order, and using
the negative initial phase gives a pure RUP trace with 31,451 additions
and 5,207,857 positive hints. The same order with the default phase gives
41,055 additions and 7,353,649 hints. The original trace contains 30,496,018
hints. The row permutation preserves the order of literals within every
clause. The remapper translates input IDs in hints and deletions and
preserves all learned IDs and clauses. Independent `lrat-check` accepted
both remapped traces against the original ordered core. Three different
seeds with the original order reproduced the same binary proof.

```sh
CORE=/tmp/c14-c17/c17.core.cnf
OUT=/tmp/c17-remap-negative
python3 remap-c17.py "$CORE" "$OUT"
timeout 40 "$KISSAT" --plain --phase=0 "$OUT/sorted.cnf" "$OUT/sorted.drat"
# Kissat exit 20 is the UNSAT result.
timeout 80 "$DRAT_TRIM" "$OUT/sorted.cnf" "$OUT/sorted.drat" -U -L "$OUT/sorted.lrat"
timeout 90 "$LRAT_CHECK" "$OUT/sorted.cnf" "$OUT/sorted.lrat"
python3 remap-c17.py "$CORE" "$OUT" --remap --profile length-stable-negative
timeout 90 "$LRAT_CHECK" "$CORE" "$OUT/c17.lrat"
python3 replay-case.py 17 "$CORE" "$OUT/c17.lrat" /tmp/c17-kernel-negative \
  --lean "$LEAN_BIN" --profile length-stable-negative \
  --hints 160000 --cache-size 3072 --timeout 240
```

The negative-phase DRAT has SHA-256
`5d388b131fa99cef34fe66ae437e3d05a64616180ea7fa1039fb1dc7d6333a6b`.
To reproduce the default-phase checkpoint, use a fresh `OUT` directory,
omit `--phase=0`, use `--profile length-stable` for both Python commands,
and set `--hints 120000 --cache-size 3072 --timeout 220` for kernel replay.

Use Kissat 4.0.4 at `8af8e56f174b778aef3aa45af9f739b2a5f492c2` and
DRAT-trim and `lrat-check` at `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`.
The independent C17 results prove unsatisfiability computationally.
The Linux kernel run passed nine default-phase bands through raw ID 22216.
It was stopped once the smaller negative-phase replay was underway. The
negative-phase replay passed eleven bands through raw ID 26350, covering
10,785 of the 31,451 additions. Both audits list only `propext`,
`Classical.choice`, and `Quot.sound`. Resume with the same profile and
schedule and add `--resume` to the kernel command above. The full kernel
refutation is now complete; see the section above. The parallel research
branch has separately checked the terminal refutation conditional on its
seed clauses and the method for joining serial and independent bands.
See [the parallel replay checkpoint](https://github.com/Aafimalek/novel-discoveries/commit/b4b1ed0461a0d8b54d7e9b3950bcf654dbd56168).

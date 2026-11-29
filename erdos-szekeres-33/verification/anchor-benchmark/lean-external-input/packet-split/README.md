# Spread-quartet orientation split

The exact target is the canonical `anchor-7-32.cnf` with 37,365 variables, 474,144 clauses, and SHA-256
`7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95`. Its
Lean-checked geometric reduction is documented in the parent directory.

This partition branches on the four increasing triples in the zero-based
quartet `(0, 10, 21, 31)`. The DIMACS variables are `245, 255, 420, 3585`.
The canonical parent already contains the corresponding six-clause signotope
packet as its ordered clauses 277099 through 277104. Each cube preserves the
entire ordered parent and appends four signed units. The sixteen cubes
exhaust all Boolean assignments to those variables.

Eight cubes have one-addition pure-RUP LRAT refutations. Each proof reads
the four appended original units and the falsified packet clause, then
adds the empty clause. An independent program checked the exact ordered
input bindings and replayed all eight refutations with the original
`drat-trim` project’s LRAT checker. The remaining cubes are `0000`, `0001`,
`0011`, `0111`, `1000`, `1100`, `1110`, and `1111`.
Kissat timed out after 60 seconds in `0011`, with exit 124. Its partial
proof file has SHA-256
`04310aac05fa9600ab16eef65c079611ac57638b7f3c68e473045b1f801fc21b`.
No result for that cube or for the geometric endpoint follows from the
timeout. A satisfying assignment to a cube would still require a
geometric realization.

## Replay

Use CPython 3.10 or newer for the scripts. The upstream `drat-trim` commit
was `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. The replay binary had SHA-256
`d6829f281eb859be83cabdc9d0ac3f265589bbccc6f3cf46a38c8441c7c701c6`.
The Kissat build was 4.0.4 at commit `8af8e56f174b778aef3aa45af9f739b2a5f492c2`
and binary SHA-256 `bcfe2d809b9870d68f407a59e946ba8f4e6d6e25be827139870e6a38c1b98021`.

From this directory, point the environment variables at the canonical target
and built tools. The output directory must not exist when staging starts.

```sh
python3 stage_packet_split.py "$TARGET" "$CUBES"
cmp manifest.json "$CUBES/manifest.json"
python3 verify_packet_split.py "$TARGET" "$CUBES" "$LRAT_CHECK"
timeout 60 nice -n 10 "$KISSAT" "$CUBES/cube-0011.cnf" "$CUBES/cube-0011.partial.drat"
```

The [manifest](manifest.json) pins the ordered inputs and LRATs. The
[checker log](independent-check.log) and [solver log](cube-0011.solve.log)
record the observed runs. A second bounded run used `--unsat` on
`0111` and also exited 124 after 60 seconds. The partial DRAT has
SHA-256 `f427e8f7f2a15130198d0ddf3f2fa18e9cb710623253ccce6107f89bde768d77`.
The exact command and captured output are in
[the second solver log](cube-0111.unsat-mode.log). The next method
tested was the [restricted two-insertion search](../../../replacement32/README.md).

## Lean reduction for the surviving cubes

`ES33.ExternalInput.es33_of_parsed_target32_quartet_lrats` concludes that
every injective planar configuration `p : Fin 33 ↪ Plane` in
`GeneralPositionAll p` has a seven-point subset in convex position.
Its inputs are acceptance of the exact parent by `parseTarget32`,
acceptance of the six-row packet at its designated ordered positions,
and, for each of the eight allowed four-bit values, a parsed cube plus
LRAT actions accepted by `checkParsedQuartetProof`. The cube checker
compares all parent rows and the corresponding four signed units.
`quartetAllowed_of_satisfies` proves inside Lean that each parent model
selects an allowed cube. No further certificate is required for the
eight packet-forbidden cubes in this conditional theorem.

Use the [parent replay](../README.md) to build the pinned dependency
objects and let `BRIDGE_OBJECTS` point to its object directory. From this
directory, use a fresh `QUARTET_OBJECTS` directory:

```sh
python3 replay_lean.py --lean "$LEAN" --objects "$BRIDGE_OBJECTS" \
  --mathlib-packages "$MATHLIB_PACKAGES" --out "$QUARTET_OBJECTS" \
  --target "$TARGET" --cubes "$CUBES"
```

The strict build uses Lean 4.36.0 revision
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and checks the Mathlib package
revisions against the project's manifest, including Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The theorem's `#print axioms`
uses only `propext`, `Classical.choice` and `Quot.sound`. The eight
allowed-cube LRAT premises remain open. [The clean build and runtime log](lean-replay.log)
also records acceptance of the exact parent packet and the independently
replayed forbidden-cube `0010` LRAT by the Lean executable checker.

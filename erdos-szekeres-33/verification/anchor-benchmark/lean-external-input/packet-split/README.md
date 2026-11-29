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
record the observed runs. Try `0111` with the same bounded command after
replacing the two `0011` path components.

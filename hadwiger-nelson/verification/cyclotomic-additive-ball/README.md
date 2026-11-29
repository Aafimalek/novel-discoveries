# Connected additive cyclotomic balls

Let zeta be a primitive 42nd root of unity. Use the first-order unit pole u from the [denominator-seven catalogue](../g449/prime-seven-catalogue/README.md). For a pole limit B, take all unit directions zeta^k u^n with |n| <= B as steps, and include the origin, the steps, and every sum of two steps. The graph is connected because the summands are themselves vertices and every step is unit length. It is induced by Euclidean unit distance. This builds one additive neighborhood using all selected directions at its common origin.

All coordinates are over denominator 7. The replay regenerates the complete set of 273 unoriented unit directions for such differences by multiplying exact cyclotomic coordinate vectors, using the written completeness of the prior catalogue. It compares the independently generated direction set against the pinned TSV and verifies each exact norm modulo Phi42. It then enumerates edges by exact translation membership, so the reported proper colorings cover all unit edges.

- B=1 gives 7,939 distinct points, 38,682 edges, and 63 unoriented unit displacement classes. The listed six-coloring checks on every edge. Both bounded five-color searches stopped without a decision, first on the whole graph at 10,000 conflicts, then on its 7,687-vertex 5-core at 15,000.
- B=2 gives 22,051 distinct points, 102,270 edges and 105 unoriented unit displacement classes. The switch to second-order poles produced a different graph, with a six-coloring that checks on every edge.

- B=3 gives 43,219 points, 194,082 edges and 147 unoriented displacement
  classes. A 15,000-conflict search on its 42,631-vertex 6-core found a
  six-coloring. A separate solver-free replay verified every edge of the
  full graph against `colors-level3.json`.

All three coloring vectors are supplied and the replay independently checks them without any SAT solver. The optional search uses python-sat 1.8.dev24 with CaDiCaL 1.9.5. Deleting vertices of degree less than the number of colors preserves colorability, since colors can be extended greedily in reverse deletion order. The search's answers are only accepted as colorings after the direct check on the full graph.

The written geometric reasoning, exact arithmetic and the checked colorings do not decide the unrestricted six-or-seven question.

## Reproduce

Run from this directory:

    sha256sum -c SHA256SUMS
    python3 replay.py --pole-limit 1 --verify colors.json
    python3 replay.py --pole-limit 2 --verify colors-level2.json
    python3 replay.py --pole-limit 3 --verify colors-level3.json

The bounded searches used these commands with the pinned solver:

    python3 replay.py --pole-limit 1 --solve 5 --unpeeled --conflicts 10000
    python3 replay.py --pole-limit 1 --solve 5 --conflicts 15000
    python3 replay.py --pole-limit 1 --solve 6 --unpeeled --conflicts 15000 --write /tmp/colors-b1.json
    python3 replay.py --pole-limit 2 --solve 6 --conflicts 15000 --write /tmp/colors-b2.json

The recorded third-order run used the following bounded search:

    timeout 75s python3 replay.py --pole-limit 3 --solve 6 --conflicts 15000 --write /tmp/colors-b3.json

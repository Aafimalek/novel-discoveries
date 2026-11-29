# One source, six isolates: seventeen large omissions are impossible

**Written exclusion with exact computational replay, not a Lean theorem.** A weak ground-minimal height-six Frankl counterexample with exactly one forcing source and six isolates must omit at least eighteen traces of size at least three in its source-containing profile. The [previous package](../exactly-sixteen-large-omissions/README.md) handles sixteen and links the smaller strata. The full one-source case and the full height-six conjecture remain open.

The co-isolate maxima force all five-sets and the top. Three missing triples are necessary below each missing four-set, and each triple is contained in at most three four-sets. Hence there are at most eight missing four-sets. The census enumerates their permutation-orbit representatives; for each, it fills in the forced and remaining triple holes modulo the stabilizer. The numbers of representatives by missing-four-set count are 7, 128, 1,446, 6,865, 11,656, 5,909, 649, 16 and 0, totaling **26,676**.

Of **12,228,371** closure-height profiles, 6,435,834 lack a strict-majority isolate margin, 3,376,166 fail single-coordinate repair, and 2,412,654 fail weighted frequency. The **3,717** surviving profiles lie in **2,770** stabilizer orbits. Every one is excluded by the [existing pair-cap inequality](../exactly-six-large-omissions/README.md#pair-cap-on-two-isolates). No optimizer, Farkas certificate or additional leaf-size restriction is needed.

Run `node replay.cjs`. It also checks margins, full survivor keys and counts for the strongest-survivor pattern in each of the eight nonempty strata by direct optional-trace enumeration. See `replay.log` for the expected output.

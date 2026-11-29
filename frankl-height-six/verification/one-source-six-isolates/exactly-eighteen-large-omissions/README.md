# One source, six isolates: eighteen large omissions are impossible

**Written exclusion with an exact computational replay, not a Lean theorem.** A weak ground-minimal height-six Frankl counterexample with exactly one forcing source and six isolates must omit at least nineteen traces of size at least three in its source-containing profile. The [previous replay](../exactly-seventeen-large-omissions/README.md) ends at seventeen omissions. This is not a proof of the full one-source case or of height-six Frankl.

The co-isolate maxima force all five-sets and the top. Every missing four-set has at least three missing triples underneath it, and each triple lies in at most three four-sets. Thus at most nine four-sets can be missing. Enumerate every four-set family modulo isolate permutations, then the necessary and additional triple holes modulo its stabilizer. The numbers of representatives by missing-four-set count are 3, 41, 615, 4,306, 12,172, 11,640, 2,979, 147, 3 and 0, totaling **31,906**.

Among **11,569,775** closure-height profiles, 6,021,112 fail the strict-majority test, 3,202,531 fail single-coordinate repair, and 2,342,665 fail weighted frequency. The **3,467** surviving labeled profiles form **2,651** stabilizer orbits, all excluded by the [existing pair cap](../exactly-six-large-omissions/README.md#pair-cap-on-two-isolates). The replay needs no optimizer and no bound on the number of leaves.

Run `node replay.cjs`. The replay additionally scans the highest-survivor pattern in each of the nine nonempty strata by the direct optional-trace method and compares full profile keys, margins and counters. Expected output appears in `replay.log`.

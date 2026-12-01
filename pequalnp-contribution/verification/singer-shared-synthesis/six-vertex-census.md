# Six-input Singer restriction census

On a connected six-vertex induced restriction, normalize the monotone
fan-in-two AND/OR circuit, retain the two output cones, and append their
AND root with two incoming wires. A circuit of augmented cycle rank at
most two must have one of the [fanout templates](surplus-two.md#template-list).
The conjunction must reject zero and each singleton and agree with the
induced graph on every pair. The two outputs must each reject the
other's projected witness. In the full-profile test, their conjunction
also rejects the projection of every one of the 234 reduced quadrangles.
All these requirements are preserved by setting the other variables
to false. In particular every projected quadrangle row is below an
original rejected row.

## Exact finite enumeration

**Written reduction.** Each template uses at most eight formal leaf
positions in a component. A first writer is the OR of an independent
equal-neighbourhood support by the one-bit argument in the template
proof. Use 64-bit Boolean tables indexed by the entire six-variable
assignment space. For every multiset of formal positions, split its
positions into two nonempty parts and combine each child's tables by
AND and OR. Induction on the formula tree gives all tables. A repeated
position signal is inserted as many times as its distinct outgoing
wires require. Two formulas are equivalent for this test when their
complete Boolean tables agree.

For each graph, collect unordered output-table pairs whose AND agrees
with the empty, singleton and pair tests. Output exchange preserves
graph tests and makes it sufficient to test the two witness roles in
both orientations. On that list, apply the witness-only test and the
full-profile test separately. A missing compatible pair proves rank
at least three under the stated assumptions. No formula or circuit is
excluded through gate-size padding or a solver time limit.

**Computed replay.** For pinned orbit 0, witness IDs `(39,71)`, direct
six-subset enumeration and connected-subset growth give the same 5,994
connected induced restrictions. The graph labels are bit indices in
lexicographic order of pairs on six vertices, minimized over all
permutations.

| Graph code | Induced restrictions | Distinct graph-compatible table pairs | Witness exclusions |
| --- | ---: | ---: | ---: |
| 61 | 198 | 23 | 0 |
| 121 | 297 | 19 | 0 |
| 122 | 1,782 | 4 | 0 |
| 659 | 1,782 | 3 | 480 |
| 692 (six-vertex path) | 1,782 | 0 | 1,782 |
| 1880 (six-cycle) | 153 | 0 | 153 |

Thus **every** induced six-vertex path and six-cycle requires augmented
surplus at least three, irrespective of which witnesses are used. This
statement assumes that both monotone outputs are false at zero, as is
guaranteed by their opposing witness rejections. The witness test also
excludes rank two for 480 restrictions of the subdivided claw of code
659 (two of its three spokes have one subdivision). Code 659 with
vertices `1 2 4 14 15 18` is one example.

The full-profile test yielded the same verdicts as the witness-only
test on all 5,994 restrictions. The prior direct path rule triggered
on 42 of them. An independent small-state implementation of the old
minimax recurrence found 2,338 lower bounds of three beyond both the
old game and its direct path rule, including representatives of codes
659, 692 and 1880. The earlier exact path certificate, with vertices
`1 14 2 15 3 16`, is included as a replay control.

These are local lower bounds. The last whole-orbit game result still
gives the scoped 32-gate bound. The next game replay can use the two
graph-only exclusions and the three exact output-table pairs of code
659 as local rules.

## Replay

From this directory use Python 3.14.4 and GNU C++ 15.2. Set
`SCRATCH` to a fresh directory available on Linux.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror six_vertex_tables.cpp -o "$SCRATCH/six_vertex_tables"
(ulimit -v 2500000; timeout 45 nice -n 10 python3 -B replay_six_vertex.py "$SCRATCH/six_vertex_tables" "$SCRATCH")
```

The [replay log](six-vertex-census.log) pins source, input and output
hashes. An initial replay hit the wall cap after the compiled enumerator
had completed. The second shared-runner replay passed after caching
dense graph relabellings by isomorphism class.

### Independent representative checks

The separate projected-row engine from the original surplus-two
experiment corroborates rank at least three for the path and cycle,
each with two empty witness rows. It gives at least three for the
actual claw example and exactly two for that graph with empty witnesses.
The first reference run timed out before finishing the path. Filtering
the root candidates by the positive rows and expanding the memoization
cache made all four cases finish under their individual 30-second caps.

```sh
for case in path cycle claw-with-witnesses claw-without-witnesses; do
  (ulimit -v 2500000; timeout 30 nice -n 10 python3 -B check_six_vertex_controls.py "$case")
done
```

The [independent receipt](six-vertex-independent.log) records all four
verdicts, dependency hashes and runtimes.

## Game transfer and bounded whole-orbit attempt

The `six` mode of `witness_check` assigns local worth three to connected
induced paths and cycles on six vertices. For the subdivided claw it
projects the two witnesses to the three exported graph-659 table
pairs. Worth three applies when every pair violates one of the two
rejections in both orientations. These checks lift directly to any
larger state with the stated restricted semantics.

The transfer replay compared all 12,288 ordered pairs of six-bit
witness masks across the three recognized graphs against the exact
table generator. All 16,384 control pairs on unrecognized graphs
also passed. The orbit-0 threshold-11 run hit the 60-second wall
limit with exit 124 and gave no verdict. The global scoped bound
remains 32 gates. Both receipts record the build inputs and hashes.
A different next run can use the previously computed witness-free
game as a state-by-state upper bound for this threshold search.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror six_vertex_tables.cpp -o "$SCRATCH/six_vertex_tables"
g++ -std=c++20 -O3 -Wall -Wextra -Werror six-vertex-worth-control.cpp -o "$SCRATCH/six-vertex-worth-control"
python3 -B check_six_vertex_transfer.py "$SCRATCH/six-vertex-worth-control" "$SCRATCH/six_vertex_tables"
g++ -std=c++20 -O3 -Wall -Wextra -Werror witness_check.cpp -o "$SCRATCH/witness_check"
python3 -B -c 'from replay import problem; p=problem(0); print(*p[0], sep="\n"); print(0, *p[2])' > "$SCRATCH/orbit0.txt"
(ulimit -v 2500000; timeout 60 nice -n 10 "$SCRATCH/witness_check" 11 six < "$SCRATCH/orbit0.txt")
```

The [exact compressed recurrence](threshold-moves.md) resolves the
orbit-0 threshold-11 run in 0.90 seconds. Orbit 0 stays at game value
10 with the six-vertex worths.

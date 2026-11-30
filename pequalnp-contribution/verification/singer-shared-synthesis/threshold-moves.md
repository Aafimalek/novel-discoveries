# Exact compression of the Singer threshold game

Let (V(S)) be the value of the witness-aware restriction game on a
connected induced state (S), with the local rules in
[six-vertex-census.md](six-vertex-census.md). Let (F(S)) be the maximum
of (V(H)) over nonempty connected induced subgraphs (Hsubseteq S),
with (F(arnothing)=0). These definitions apply to the original
witness-aware game and both of its six-vertex rule sets.

For every threshold (k>3) and every connected induced state (S),
(F(S)ge k) if and only if (V(S)ge k). For every nonstar state, the
forced-move calculation needs only complete leaf classes and the
remaining single vertices. These are written recurrence identities.

## Forced moves

Once the adversary deletes (D), the optional further deletions within
its leaf class can only decrease (F), by its definition as a maximum.
The prover's response therefore attains (F(Ssetminus D)) without any
further deletion. It suffices to take the maximum over the components
of (Ssetminus D).

Among adversarial deletions contained in a fixed leaf class, deleting
the complete class minimizes this quantity, again by monotonicity.
This complete-class deletion is a legal move whenever the class has
at least two members. Classes of size one and vertices outside these
classes are already covered by the singleton moves.

## Free restrictions above three

All local worths are at most three. At (k>3), a winning state (S)
satisfies (F(S)ge k) immediately. Conversely, suppose (V(S)<k).
If (S) is a star, every connected (Hsubseteq S) is a star and
has worth at most one. For a nonstar (S), choose a legal deletion
(D) with (F(Ssetminus D)<k-1), which exists by the forced-move
recurrence. For every connected induced (Hsubseteq S):

- If (Dcap H) is empty, (V(H)le F(Ssetminus D)<k).
- If (H) is a star, it has worth at most one.
- Otherwise (Dcap H) is a legal forced deletion in (H).
  A singleton stays a singleton. If (D) was a common-neighbour leaf
  class, any leaf of (D) retained in the connected nonstar (H)
  retains its unique neighbour and is still a leaf. This move leaves
  (F(Hsetminus (Dcap H))le F(Ssetminus D)<k-1).
  Its charged response and every local worth are below (k).

Thus every (H) fails threshold (k), proving the identity.

## Exact checks and orbit-zero result

The independent Python recurrence explicitly enumerates all connected
induced restrictions and all original legal deletions and extensions.
It takes the local values from the compiled implementation so this
test isolates the recurrence change. It agreed on 24,329 connected
states across 1,051 small graph and witness profiles, including 10
states reaching threshold four. The fixtures include all bipartite
graphs on a fixed three-by-three vertex split, plus larger controls.

On the pinned orbit-0 input, the optimized `six` run returned
(F(G)<11) in 0.90 seconds. The earlier checked witness-aware lower
bound (F(G)ge10) also applies with the added local worths. Thus the
augmented game still has exact value 10 on orbit 0 and yields no
increase of the uniform scoped 32-gate bound. The same recurrence
with a new local worth greater than three would require raising its
cutoff. The orbit computation is an exact computation.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror threshold-move-control.cpp -o "$SCRATCH/threshold-move-control"
g++ -std=c++20 -O3 -Wall -Wextra -Werror witness_check.cpp -o "$SCRATCH/witness_check"
(ulimit -v 2500000; timeout 35 nice -n 10 python3 -B check_threshold_moves.py "$SCRATCH/threshold-move-control")
python3 -B -c 'from replay import problem; p=problem(0); print(*p[0], sep=chr(10)); print(0, *p[2])' > "$SCRATCH/orbit0.txt"
(ulimit -v 2500000; timeout 30 nice -n 10 "$SCRATCH/witness_check" 11 six < "$SCRATCH/orbit0.txt")
```

The [replay log](threshold-moves.log) pins each source and the ordered
orbit input. The first replay script supplied a malformed Python
newline literal during input generation and exited before solving.
The corrected command above passed both checks.

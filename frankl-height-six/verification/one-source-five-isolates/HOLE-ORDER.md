# A conditional two-insertion repair for the two five-isolate profiles

Written argument only; not Lean-checked. It constrains the two residual profiles,
but does not establish that either is impossible.

Let B be the source-avoiding union-closed family of nonempty sets in the
weak ground-minimal family G, and let x be an isolate with a strict majority
in B. The full ground belongs to G and strictly contains all of B. Suppose
no singleton {x} lies in B. Put

    H = {A in B : x in A and A minus {x} not in B},

partially ordered by inclusion. For any upper set U of H, adjoin to B
the sets obtained by deleting x from the members of U. The resulting
family B' is union-closed. To see this, write each new member as A minus
{x}. Its union with an original x-containing set is the original union.
Its union with an original x-avoiding set D, or with a new set arising
from an original E, is respectively (A union D) minus {x} or
(A union E) minus {x}. The corresponding x-containing original union
lies above A. Its omission was already in B or was inserted because
U is upward closed.

The existing simultaneous single-coordinate repair height argument applies
unchanged. Lift any chain from its first new member onward by reattaching x
to the whole suffix. Original suffix members lift into B by union with
the preimage of the first new member; new members lift to their original
preimages. At most one strict step is lost, which can be restored by
appending the full ground of G. This preserves the height-six limit.
Insertions are nonempty and do not enlarge the ground.

For either residual five-isolate profile, every point other than x,y has
doubled deficit at least two in B. For a high isolate this follows from
its frequency 16 in the source-containing fiber of size 29 or 30; for a
leaf, its presence in every member of that fiber gives a stronger bound.
Thus adding two x-avoiding sets can never create a strict majority at
one of those points.

* **Two majorities:** x and y both have doubled surplus one. Any
  two-element upper set in H whose members avoid y would complete a
  repair (both inserted sets avoid x,y). This is impossible in a
  weak ground-minimal counterexample. The same restriction holds with
  x and y swapped. In particular there cannot be two maximal x-holes
  both avoiding y.
* **One majority and one tie:** x has doubled surplus two and y is
  tied. Since deleting x is injective on the x-containing sets, H has
  at least two members. Any two-element upper set in H with at least
  one member avoiding y would complete a repair. Therefore every
  y-free x-hole must have at least two strict supersets in H: otherwise,
  its principal upper set has size two, or it is maximal; in the
  maximal case add any maximal member of H with that one removed.
  The resulting two-element upper set would be a contradiction.

These are necessary restrictions on actual leaf sets, not constraints
on traces alone. They have not yet been used to exclude the surviving
trace profiles.

# Both seven-omission residual profiles are impossible

**Written theorem with exact checks of its two premises; not a Lean proof.** In a weak ground-minimal counterexample to the height-six union-closed assertion with exactly one forcing source and six isolates, the source-containing isolate traces must omit at least eight traces of size at least three. The [seven-omission census](../exactly-seven-large-omissions/README.md) leaves just two profiles up to permutation. This note eliminates both for every leaf count.

## Setup and checked chains

Use masks x=1, y=2, z=32, and let H={4,8,16} be the other three isolate coordinates. Write P for the source-containing traces, B for the avoiding family, and L for the number of leaves. In both profiles, the large holes are 7,11,13,14,15,19,35, the only singleton is z, and the empty trace is absent. Every P-member has the source and all leaves. The full trace in B includes the avoiding maximum and all L maxima omitting one leaf; in particular it has at least L+1 members. Only x and y can have positive doubled surplus in B. Every leaf has doubled deficit at least |P|. The smaller-ground minimality of the original family forces some strict majority in B.

For a in H let B_a be the B-members with intersection with H exactly {a}. Fixing its flags for x,y leaves L+1 variable coordinates (the leaves and z). Here are the two P-chains for a=4,8,16, in order:

    36 < 37 < 39 < 47 < 63     36 < 38 < 39 < 47 < 63
    40 < 41 < 43 < 47 < 63     40 < 42 < 43 < 47 < 63
    48 < 49 < 51 < 55 < 63     48 < 50 < 51 < 55 < 63

All comparisons are inclusion. Appending the indicated chains above a B-chain shows that the 00 slice of B_a has height at most one and that each exclusive flag slice (10 and 01) has height at most two. The last three terms give a height bound of three for the entire B subfamily whose intersection with H is contained in {a}. Each nonempty exclusive slice is union-closed and has at most L+2 members, using disjoint nonempty omissions of its proper members from its maximum. We also use the [join-count inequality](../at-most-three-large-omissions/README.md#coupling-the-actual-slices): for two fixed slices of height at most two on L+1 coordinates, their union slice has size at least the sum of their sizes minus L+2, even if a slice is empty.

For distinct j,k in H, write d_j=|B|−2f_B(j). The number of B-members avoiding both j,k equals f_B(j,k)+(d_j+d_k)/2 by inclusion-exclusion, and f_B(j,k)≥L+1. It counts B_a and the members with empty intersection with H, where a is the remaining active isolate.

A member is join-irreducible here if it is not a union of two strictly smaller members. In a finite union-closed family every member is a union of irreducibles below it, by induction on inclusion. Deleting a single irreducible preserves union closure. In the deletion arguments below the resulting family stays nonempty since |B|≥|P|. Its ground is strictly smaller than the original ground, and deleting members cannot increase height. We also reuse the [single-coordinate repair](../../at-least-five-isolates/multiple-repair.md), which applies because the low isolate singleton is absent and the original full maximum lies strictly above B.

## Optional pair mask 29440

The six P-margins are (1,1,−7,−7,−15,−17). No B trace avoids H: traces 0 and 32 are forbidden by the six-chain starting at 32, and the other six traces in {x,y,z} are unsafe since their union with 32 is not in P. Thus all B members have at least one active isolate. Odd |B| is necessary for a strict majority of x or y. If only one had doubled surplus one, all other deficits would be at least one and the single-coordinate repair would apply. Both surpluses are therefore one. A 11 member cannot be irreducible: deleting it would remove both unit surpluses and increase every other surplus by at most one.

The inclusion-exclusion count above gives |B_a|≥L+8 for each a. If B_a has no 11 member, union closure prevents having both exclusive flags, and the size is at most L+3. Thus B_a has a 11 member. Decompose it into irreducibles below it. No irreducible has flag 11 and none has empty active trace, so B_a contains members of both exclusive flags.

Let a_i,e_i,s_i count B-members with i active isolates in flag classes 00, exclusive, and 11; b_i=a_i+e_i+s_i. Both unit surpluses give Σs_i=Σa_i+1. Summing the three active deficits gives b_1−b_2−3b_3≥29. Eliminating s_1 yields

    e_1 ≥ e_2+3e_3+2a_3+2s_2+4s_3+28−2a_1.

Here a_1≤3, e_3≥2 by joining the three groups in each exclusive flag, s_2≥3 by joining singleton 11 groups in each distinct pair, and s_3≥L+1. Hence e_1≥e_2+4L+38. Applying the join count to the three unordered active pairs for each exclusive flag gives e_2≥2e_1−6(L+2). Together these give e_1≤2L−26, contradicting e_1≥4L+38.

## Optional pair mask 31488

The margins are (2,0,−6,−6,−14,−18). The only possible B traces avoiding H are 2 and 34. The five-chain 34<38<39<47<63 gives a joint height bound of one, so there is at most one B-member in their combined family (which is union-closed). If |B| were odd, the only majority would have surplus one and all other deficits would be at least one; repair applies. For even |B|, x has surplus two; y must tie, or all other deficits are at least two and repair still applies.

Every actual 11 member A lies above at least two 10 members. To prove this, use the following deletion facts. There exists an irreducible 10 member globally: since x has strictly greater frequency than y, there is a 10 member, and a minimal 10 member is irreducible. Delete any such D. A subsequent deletion of any irreducible 11 member would make both x and y tied, leaving the other frequencies at most half because their deficits were at least two. Hence after deleting D no 11 is irreducible. As A survives, it decomposes into irreducibles of that reduced family, including a 10 below it. This proves at least one 10 below A in B. If there were just one, it would itself be minimal among 10 members, hence an eligible D, and its deletion would force a different 10 below A. Therefore there are at least two.

Two distinct 10 members below A yield a strict two-chain of 10s below A, using their union if incomparable. This creates a three-chain ending at A. Two distinct 11 members of B_a would give a comparable pair of 11s there (take a union if needed), extending such a three-chain to length four inside the active-subset family for a, which has height at most three. Thus each B_a has at most one 11 member.

If both exclusive slices of B_a are nonempty, each cross union equals the unique 11 member. On the L+1 free coordinates let X,Y project the two maxima, so their union projects the unique 11 member. Each proper member of the first slice omits a nonempty subset of X; its union with Y equals X∪Y, so its omission lies in Y. Likewise the other omissions lie in X. The omissions are disjoint on each side by height two, and across sides because every cross union equals X∪Y. There are at most L+1 proper members across the two slices, hence at most L+3 exclusive members including the maxima. If one slice is empty the stronger bound L+2 suffices. Adding at most one 00 and one 11 gives |B_a|≤L+5. But avoiding the other two active isolates requires at least L+7 sets by the inclusion-exclusion count, with at most one outside B_a. So |B_a|≥L+6, a contradiction.

Run `python3 verify-residual.py` to check masks, margins, safe traces, chains and arithmetic constants. This checker does not certify the general set-theoretic argument in Lean. Eight or more omissions remain.

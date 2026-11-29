# Exact numeric addresses for every clause family

**Written indexing argument and exact replay, not a Lean external-file theorem.** This supplies reversible row addresses for the cap, cup, cross and packet families, suitable for checking solver-input chunks by body position. It does not prove unsatisfiability.

All ranges below are for increasing labels and use zero-based offsets in the clause body. Let L be the cap or cup limit. Each pair (a,c) has one positive length-two unit, one negative length-L unit exactly when c−a+1≥L, and one implication for each length 3 through min(L,c−a+1). Its row count is therefore min(L,c−a+1)−1 plus the indicator of the negative unit. Keep this order when addressing the slots.

For a triple (a,b,c), let W be b−a+2 on the cap side or c−b+2 on the cup side, D=min(L,W), and E=n−1−c or a respectively (the available end extensions). Every state of length 3 through D gives one support row, and each such state of length strictly below L gives E extension rows. The corresponding block has size

    max(D−2,0) + E·max(min(D,L−1)−2,0).

Within a valid triple block, the support row of length d is at offset (d−3)(1+E). Indeed all earlier lengths are strictly below L; their complete groups have one support and E transitions. Subsequent offsets are the end-extension rows for that length in endpoint order, and none exist when d=L.

The cross rows of a pair (a,c) use cap length s, cup length k+2−s. Writing W=c−a+1, their allowable s form the interval from max(2,k+2−min(B,W)) through min(k,A,W), with length zero if reversed. Each increasing quartet contributes exactly six ordered packet rows. The cumulative weights over the increasing tuples therefore locate every row and give an inverse: find its nonempty prefix interval, then divide by the local group size where appropriate. Zero-length blocks share an offset but own no positions. No reversal claim is made for invalid typed addresses.

The replay builds the sign, pair and triple dictionaries by enumerating their keys, then evaluates literal payloads at the decoded addresses. It exhaustively compares inverse addresses, signed literal order, and the emitted stream against the [previous arithmetic emitter](../../packet-family-serializer/README.md). Results:

- 1,350 small parameter settings, with 1,343,175 rows.
- All 474,144 body rows of the 32-label target with 37,365 variables.
- Target cap/cup/cross/packet offsets 0, 141908, 256465, 258384, and end 474144. The emitted target digest is the same as the published generation receipt.

The earlier independent comparison actually read the external file. This new run compared two generated streams and the pinned digest; it did not reread that external file. An optional flag compares the actual file byte for byte when present. The [Lean sign, pair and triple ID theorems](../lean-side-triple-rank/README.md) are separate. Connecting these row addresses and canonical external-loader behavior to Lean remains open.

    sha256sum -c SHA256SUMS
    python3 replay.py
    # Optional: python3 replay.py --target-external anchor-7-32.cnf

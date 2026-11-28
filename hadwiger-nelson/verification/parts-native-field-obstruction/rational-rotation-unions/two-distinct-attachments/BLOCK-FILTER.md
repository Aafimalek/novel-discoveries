# A palette-extension filter for native blocks

This is a written finite-graph argument, not a Lean proof or a bound on the chromatic number of the plane.

Fix a proper coloring of each block of a finite graph using labels from `0,...,4`. To add a block after other blocks have been colored, its current labels can be permuted. Each edge to a colored block forbids one pair (local label, already assigned color). A permutation avoiding the forbidden pairs extends the coloring and leaves all edges internal to the new block proper.

* **At most four crossing edges.** Each forbidden pair excludes only 4! of the 5! permutations. Thus four crossing edges cannot exclude all permutations. Delete blocks whose weighted degree is at most four (count individual crossing edges, not neighboring blocks); if all blocks disappear, reinsert them in reverse order to get a five-coloring. This is a sufficient test only.
* **Hall's exact criterion.** Join a local label to each allowed color in a 5-by-5 bipartite graph. An extension exists exactly when this graph has a perfect matching. If no matching exists, Hall's theorem gives a set of `a` rows whose allowed columns number at most `a-1`. The forbidden pairs then contain an `a`-by-`(6-a)` rectangle. Conversely, such a forbidden rectangle violates Hall's condition. Therefore with at most seven distinct forbidden pairs the only possible obstructions are an entirely forbidden row or column.
* **Two four-colored blocks.** If all colored neighbors are in one block using at most four colors, and the new block also uses at most four labels, one column and one row are free of forbidden pairs. Thus neither full row nor full column can occur. With at most seven distinct forbidden pairs the two fixed colorings combine. The eight-pair threshold is sharp for this fixed-palette test: forbid columns 0–3 on rows 0 and 1. Both rows would have to use color 4. This example does not imply a six-chromatic graph; other colorings of the blocks may work.

The matching criterion applies to fixed internal colorings. Failure of one palette assignment does not exclude a five-coloring of the graph; a surviving weighted 5-core does not establish one either.

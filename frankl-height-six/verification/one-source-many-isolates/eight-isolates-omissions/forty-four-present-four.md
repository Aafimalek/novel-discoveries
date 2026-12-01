# Present fours at budget 44

Under the one-source, eight-isolate, weak ground-minimal
height-at-most-six hypotheses of the budget-43 exclusion, assume
at most 44 omissions at ranks at least three. Every present
four has a present five-extension. This is a written proof with
an exact check of the finite replacement counts.

Suppose a present four (A) has no present five-extension.
Its four extending fives and its sixteen single-replacement
fours are absent. These four holes require 48 incidences with
missing triples. The four internal triples have degree four
and the other triples have degree at most two into the
replacement family. Thus at least 20 triples are absent, leaving
at most four extra holes beyond the forced counts.

A missing six would require five internal five holes and
ten internal four holes. At most two of the four forced fives
and at most eight of the sixteen forced fours lie within any
six. This would require three new five holes, two new four
holes and the six itself. Hence every six is present.

The sixteen replacement fours of a different present four
have at most six overlaps with the replacements of (A).
If it also lacked a present five-extension it would force
at least 26 four holes in the union, whereas at most 20
are available. Thus all other present fours have present
five-extensions.

An outside triple loses at most two mandatory four-extensions.
If it has no present four above it, it needs at least three
extra four holes. Two distinct triples share at most one
four-extension, so at most one outside triple can be exceptional.
If it exists, there are at most five missing fives in total,
and the outside triple has a present five-extension. Every
trace of rank at most two has at least four outside triple
extensions and can reach a nonexceptional outside triple.
The usual chain caps make their scores nonnegative.

The four internal triples lie below the four-member present
chain through (A), a six, a seven and the full trace.
At most one missing internal slice repeats with a negative
score because a join of members at two such triples yields
a three-member avoiding chain below that chain. Its cost is
at most (2L), and the total cost at present internal triples
is at most eight. Without an outside exceptional triple,
(Sge8(L+1)-2L-8-16=6L-16>0). With one, its cost is at most
(2L) and there are at most five missing fives, giving
(Sge8(L+1)-4L-8-10=4L-10>0). Thus either case contradicts
the weak frequency inequality.

More generally, an exceptional triple cannot lack all ten of
its five-extensions at 44 omissions. Those five holes and the
exceptional triple's four-shadow require at least 25 four holes
and 15 triple holes. Any present five has three six-extensions,
so the preceding bound of at most two missing sixes gives a
present six-extension. Along with the pair-star reduction, this
recovers the general chain and score prerequisites for the
44-omission projection.

Run `python3 -B check-budget44-present-four.py` to replay the
[replacement counts and score margins](budget44-present-four.log).

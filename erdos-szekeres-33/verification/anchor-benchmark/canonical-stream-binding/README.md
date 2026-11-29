# ES33 canonical text-to-row binding, one lightweight batch

This package adds the previously missing *byte chunk composition* layer
to the existing numeric clause address audit. It neither recomputes a
new prefix rank nor claims to have proved full external DIMACS equality.

## Exact lexer and composition proof

The canonical grammar accepts exactly an LF header with words
p, cnf, decimal V, decimal M, then M LF-terminated clause lines. Words
are separated by exactly one ASCII space. Decimal naturals have no
leading zero except zero itself; negative words must have positive
magnitude and do not appear in the header. Each body line ends with a
literal zero word; every earlier word represents a nonzero integer
whose absolute value is at most V. A clause can be empty. General
DIMACS comments, CRLF, permissive whitespace and wrapped clauses
are deliberately not supported; this is the observed canonical writer
format.

**Unique word decoding.** Folding a sequence of decimal digits with
x ↦ 10x+d evaluates its base-ten value by induction. The numerals
with initial nonzero digit identify a unique natural by repeated
quotient/remainder by ten, and the zero case has only one spelling.
The optional minus is disjoint from positive number spellings and is
forbidden for zero. Consequently rendering and parsing valid
canonical words are inverse. Space and LF never occur in those
words, so splitting by each delimiter is unambiguous.

**Chunking lemma.** For any byte sequence x, let L(x) be the ordered
list of all lines ending at each LF, excluding the delimiters
themselves, and let U(x) be the remaining suffix after the last LF.
Thus U(x) has no LF; trailing LF makes U(x) empty. Then for all x,y,

    L(xy) = L(x) ++ L(U(x)y)
    U(xy) = U(U(x)y).

Indeed the LF positions in xy are first exactly those in x; between
the last LF in x and first LF in y the bytes are U(x) followed by
the first part of y. All subsequent boundaries are unchanged.
Induction over chunks proves that the decoder's complete line list
and pending suffix are independent of split points, even inside the
header, sign or decimal token. The line fold is deterministic,
including its first failed check, so header, row clock, ordered rows
and successful EOF are also independent of splits.

**Content, not a checksum.** The row callback compares each parsed
row at zero-based counter i to the prior combinatorial address
oracle's actual ordered signed literal list at i. An accepted stream
therefore has exact equality of ordered row lists to that oracle:
equal lengths by the checked header/EOF and equal indexed elements
by the callback. This is the direction needed to later bind a
loader; neither the header nor a digest supplies the equality.

## Replay and scope

    python3 -B stream_binding.py
    python3 -B stream_binding.py --external /path/to/actual.cnf

The first command performed 74,731 decimal word checks, exhaustively
tested 666 two-cut segmentations of a fixture including the empty
clause, rejected 19 malformed payloads and also rejected an altered
but canonically formatted literal. It additionally replayed every
row for 63 smaller tuples and the complete 474,144-clause n=32
locally regenerated canonical stream, using the independent earlier
arithmetic writer as producer and the numeric address decoder as
content oracle. No externally loaded target file was present in this
environment, so no fresh external-file result is claimed. The second
command reads a supplied external file directly in chunks and compares
actual bytes through the lexical/row checks. Its SHA-256 print is an
archival label only. The package uses the existing sibling
numeric-clause-address for the prior numeric address oracle and generator.

StreamFoldCore.lean is an Init-only drafted generic Lean chunk
composition lemma for a deterministic byte transition with failure.
Its two proofs are structural inductions, but **not compiled**:
no Lean executable, elan shim, or old pinned toolchain was found
in the active image, and no download was attempted. Formal adoption
still needs the concrete parser correspondence, the all-family
numeric-address-to-internal-CNF theorem, and a proof that the actual
solver/certificate frontend consumes these ordered rows. No solver,
UNSAT check, Git write, or new conjecture verdict is involved.

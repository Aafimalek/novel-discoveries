# Original LRAT checker receipts

The [pentad partition](../PENTAD.md) identifies 74 leaves whose
ordered parent and decision units have packet RUP conflicts.
These JSONL receipts record independent replay with the pinned
original `lrat-check`. Each record contains the actual leaf CNF hash,
one-addition LRAT and hash, binary hash, exit status, and raw checker
output. Leaf CNFs and proofs regenerate from the exact target.

From the cube-and-conquer directory, with a fresh output directory:

```sh
python3 -B replay_pentad_lrat.py "$TARGET" "$PENTAD_STAGE" "$OUT" \
  --checker "$LRAT_CHECK" --seconds 15
```

The script demands SHA-256
`e9a774c0a87e01c072a507366adf5a95a02a2fca277822f0a2c6ade653787a14`
for the original checker. It runs at most one checker at a time,
with nice value 10, a 2,500,000-KiB address-space cap, and a
15-second default timeout per leaf. Use `--roots 0000 0001` to
replay a subset. Each success is saved immediately to its root's
log. All 74 packet-conflict leaves passed, with 14, 15, 16, 15, and 14
independent acceptances in canonical order `0000`, `0001`, `0011`,
`0111`, `1111`. The 40 packet-open leaves still need certificates
before the five canonical roots can be refuted.

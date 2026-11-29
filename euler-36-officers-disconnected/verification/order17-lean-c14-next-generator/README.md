# C14 next-row source generation recovery

**Renderer recovered and regression-tested; no new Lean check.** The exact connected Lean proof remains at [627 learned steps](../order17-lean-c14-archived-first627/README.md). We recovered the [archived factored renderer](../order17-lean-c14-archived-first615/README.md) and made the target raw row, dense slot and hint length configurable. With the saved 11658 control metadata it recreated all **87 generated Lean modules** and the row metadata byte for byte. The compile order also matched apart from the original separately assembled final audit wrapper.

For the control, unpack the first615 source archive at its verified published SHA-256 and run:

    python3 generate-polarity-row.py /dev/null /dev/null out --control-meta hard-row/src/row11658.json

Compare the output with the original `hard-row/src`. The metadata-only option is restricted to this control and is not a check of an external LRAT input or a Lean proof.

For the next step, once the exact core and trace are recovered, use:

    python3 generate-polarity-row.py core.cnf core.lrat out --slot 9452 --raw-id 11673 --hint-count 580

The normal path verifies both archived input hashes and reconstructs the ordered unit implications from the live raw rows. It does not run Lean. The pinned compiler and complete Lean object/source dependency closure must then verify the generated segments and their final attachment to `exactArchiveThrough9452`. Neither next-row input replay nor compilation was possible in this workspace. No additional learned step is claimed.

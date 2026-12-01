#!/usr/bin/env bash
# join17.sh MODULE_SPEC... : build modules into olean17 on the flattened size-17 base.
# Kernel-band objects (FastRupDriver chain, byte-identical) are taken from olean/.
# Each case: CASE (a stage name) expands to <TAG>CoreOk and <TAG>Linked of stage/CASE.
H=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-small/euler-36-officers-disconnected/verification/small-sizes-lean
W=/var/tmp/claude-small
specs=()
for x in "$@"; do
  if [ -d "$W/stage/$x" ]; then T=${x^^}; specs+=("${T}CoreOk=$W/stage/$x/${T}CoreOk.lean" "${T}Linked=$W/stage/$x/${T}Linked.lean")
  else specs+=("$x"); fi
done
LEAN_MEM=${LEAN_MEM:-9000} LEAN_EXTRA_PATH=/var/tmp/claude-c17/c14:$W/olean bash $H/build-wsl.sh $W/olean17 "${specs[@]}"

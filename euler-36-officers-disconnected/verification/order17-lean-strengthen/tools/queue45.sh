#!/bin/bash
cd /var/tmp/claude-strengthen
bash runx2.sh zero XZero zeroX.u1 /var/tmp/claude-zero/zero.cnf /var/tmp/claude-strengthen/zeroX.cnf > x-XZero.log 2>&1 &
sleep 600
bash runx2.sh one XOne oneX.u3 /var/tmp/claude-families/one.noanchor.cnf /var/tmp/claude-strengthen/oneX.cnf > x-XOne.log 2>&1
wait

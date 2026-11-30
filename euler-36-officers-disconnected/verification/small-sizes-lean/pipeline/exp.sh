#!/usr/bin/env bash
# exp.sh NAME BASE SPEC TIMEOUT : solve one cube (plain kissat, no proof) and log
NAME=$1; BASE=$2; SPEC=$3; TO=${4:-1800}
W=/var/tmp/claude-small/exp; mkdir -p $W; cd $W
python3 /var/tmp/claude-small/cube.py $BASE $NAME.cnf "$SPEC" > /dev/null
start=$(date +%s)
nice -n 10 timeout $TO /var/tmp/claude-tools/kissat/build/kissat -q $NAME.cnf > $NAME.out 2>&1; rc=$?
echo "$NAME rc=$rc $(( $(date +%s)-start ))s spec=$SPEC" >> $W/results.log
rm -f $NAME.cnf

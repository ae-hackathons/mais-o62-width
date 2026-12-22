#!/bin/bash
cd "$(dirname "$0")"
PY=${PY:-python3}   # needs numpy, scipy, sympy
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
while read -r p a b mode n seed delta kinds; do
  [ -z "$p" ] && continue
  nohup $PY -I falsify3.py $p $a $b $mode $n $seed $delta $kinds > out4/${p}_${a}_${b}_${mode}_${seed}_${kinds}.json 2> out4/${p}_${a}_${b}_${mode}_${seed}_${kinds}.err &
done < "$1"

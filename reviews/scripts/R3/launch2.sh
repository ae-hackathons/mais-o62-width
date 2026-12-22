#!/bin/bash
cd "$(dirname "$0")"
PY=${PY:-python3}   # needs numpy, scipy, sympy
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
while read -r p a b mode n seed delta; do
  [ -z "$p" ] && continue
  nohup $PY -I falsify3.py $p $a $b $mode $n $seed $delta > out2/${p}_${a}_${b}_${mode}_${seed}_${delta}.json 2> out2/${p}_${a}_${b}_${mode}_${seed}_${delta}.err &
done < "$1"

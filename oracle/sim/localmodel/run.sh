# bash run.sh <folder> <threads>: all runs of local-model.md. local.exe in the current folder.
D=$1; P=$2; Q=$((P<4?P:4)) # at rate 1000 a window can need 200 MB, so at most 4 threads
export LIMIT=2000000
for N in 0.03 0.1 0.3; do ./local.exe $N 40 40000 5 $P $D/n${N}_0; done
for N in 1 3 10 30; do ./local.exe $N 16 40000 5 $P $D/n${N}_0 1; done
for c in 0 1; do
  export LIMIT=2000000
  ./local.exe 100 16 4000 5 $P $D/n100_$c $((c*4000+1))
  ./local.exe 300 16 3000 5 $P $D/n300_$c $((c*3000+1))
  export LIMIT=6000000
  ./local.exe 1000 16 1000 5 $Q $D/n1000_$c $((c*1000+1))
done

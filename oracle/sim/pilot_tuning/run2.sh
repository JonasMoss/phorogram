# run.sh SET SEED TAG, needs ./out and the compiled program
R=../pilot_quality/response32.txt; K=10; [ $1 = B ] && K=8
A=$1;S=$2;T=$3; for s in "1e3 200" "1e4 80" "1e5 40" "1e2 150"; do set -- $s; for ((d=0;d<K;d++)); do ./sim2 $1 $A $d $2 $S out/${T}_${A}_$1_$d.bin $R; done; done
echo done

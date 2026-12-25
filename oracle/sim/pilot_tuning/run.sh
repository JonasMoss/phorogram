# run.sh SET SEED TAG, needs ./out and the compiled program
R=../pilot_quality/response32.txt; K=10; [ $1 = B ] && K=8
A=$1;S=$2;T=$3; for s in "1e2 200" "1e3 300" "1e4 100" "1e5 50"; do set -- $s; for ((d=0;d<K;d++)); do ./sim $1 $A $d $2 $S out/${T}_${A}_$1_$d.bin $R; done; done
echo done

Knots chosen from left to right without seeing what comes next (f is known). Exploratory, not reviewed.
online.py   optimal stopping problem for the limit constant, about 0.63 (deterministic knots 0.826, oracle 0.220)
seq.py      the rule for f = 1/2 + x at finite n; ps.py: mean losses; ref.py + orc.cpp: the oracle with fine candidate knots
            loss / (n^(-2/3) int f^(2/3)):  n = 100: before 0.611, left to right 0.677; n = 1000: 0.725, 0.665, oracle 0.168;
            n = 10000: 0.768, 0.658 (SE 0.02); n = 100000: 0.78, 0.63 (SE 0.04)
pic.py      three-rules.png (orc must be compiled: g++ -O3 -march=native -ffast-math -fopenmp-simd -o orc orc.cpp; then node shot.js)

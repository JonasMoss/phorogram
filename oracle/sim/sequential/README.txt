Knots chosen from left to right without seeing what comes next (f is known). Exploratory, not reviewed.
online.py   optimal stopping problem for the limit constant, about 0.63 (deterministic knots 0.826, oracle 0.220)
seq.py      the rule for f = 1/2 + x at finite n; ps.py: mean losses; ref.py + orc.cpp: the oracle with fine candidate knots
            loss / (n^(-2/3) int f^(2/3)):  n = 100: before 0.611, left to right 0.677; n = 1000: 0.725, 0.665, oracle 0.168;
            n = 10000: 0.768, 0.658 (SE 0.02); n = 100000: 0.78, 0.63 (SE 0.04)
pic.py      three-rules.png (orc must be compiled: g++ -O3 -march=native -ffast-math -fopenmp-simd -o orc orc.cpp; then node shot.js)

rules.cpp   other rules in the Gaussian model, on a mesh with r = 32, 64, 128 cells per natural length, paths of length 34 to 48
            (g++ -O3 -march=native -ffast-math -fopenmp-simd -std=c++17 -o rules rules.cpp; ./rules r length seconds seed)
            Excess cost per unit length over the optimum on the same mesh (standard errors at most 0.0025):
            look-ahead l natural lengths (best plan for the window with a knot at its end, keep the first bin, repeat):
              l = 1: 0.47 to 0.51, 2: 0.13, 3: 0.041, 4: 0.013, 6: 0.0018
            greedy splitting from the top: 0.056 to 0.060; then moving, adding, deleting single knots: 0.026 to 0.029
            greedy merging from the finest mesh: 0.244, 0.27, 0.286 for r = 32, 64, 128 (no limit in sight); then single moves: 0.025
            blocks of length T with knots forced at their ends: about 0.55 per forced knot, so 0.55/T for large T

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

Number of bins
counts.cpp  bins per natural length in the Gaussian model, r = 16, 64, 256, 1024 cells per natural length
              optimum 1.61, 2.20, 2.92, 3.77 (last SE 0.07); look-ahead 4: 1.61, 2.19, 2.92, 3.76; splitting 1.54, 2.01, 2.57, 3.25;
              merging 1.23, 1.22, 1.18, 1.14
              longer than half a natural length, r = 1024: optimum 0.59, look-ahead 0.57 to 0.60 (l = 2 to 6), splitting 0.62, merging 0.72
cnt.cpp     occupied bins / (n^(2/3) int (f|f'|)^(1/3)) on data from 1/2 + x
              splitting 0.648, 0.560, 0.499 for n = 10^3, 10^4, 10^5 (the last one suffers from rounding: some tiny splits are missed)
              look-ahead and oracle with 20 candidate knots per gap: the same within noise from l = 3 on (0.44 at n = 1000, too low because of the candidates)
itoc.py     left to right: the constant of n^(2/3) int (f|f'|)^(1/3) is 1 / int nu(bin still open at t) dt, nu the excursion measure
            with nu(length > t) = sqrt(2/(pi t)); about 0.50. On data 0.55 and 0.54 at n = 10^4, 10^5.

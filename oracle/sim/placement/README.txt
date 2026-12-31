phi.cpp       least cost per unit length in the Gaussian model on a mesh with r cells per unit (phi.txt: r, mean, SE, bins per unit)
placement.py  limiting risk of nonuniform grids for four densities, from phi.txt (run in this folder, a few minutes)
cusps.py      risk of the best linear spline against the limiting oracle risk, for cusps 1-|x|^a
fitted.cpp    same samples: risk of the best dyadic spline, of the histogram fitted to it and of the oracle histogram
              (g++ -O3 -march=native -ffast-math; ./fitted <normal|alpha> <n> <samples>; results in fitted.txt)
score.py      the tail formula c(G/T)^(-1/2) E|score|^(2/3)^(3/2) for the excess risk of a grid (results in score.txt)
couple.cpp    phi(r) for r = 2, 4, ..., on nested meshes of the same path (g++ -O3 -march=native -ffast-math -fopenmp-simd;
              ./couple <seed> <paths> 4096 40); couple.py reads the output files and gives the local exponents (couple.txt)
rule.py       samples from four densities on the line, best histogram for f with knots in a grid, five placements
              (python3 rule.py <density> <n> <samples>, at most a minute; results in rule.txt)
multilevel.cpp  phi(2), and phi(r/2)-phi(r) on common paths for r up to 4096 (same flags as couple.cpp; ./multilevel <r> <seconds>);
              multilevel.txt has r, mean, standard error, paths. Used for the constant C in brownian-constant.md, section 7

kinks.cpp, kinks.txt: excess of coarser meshes over a fine mesh on the same Brownian paths, and beta, the sum of
|jump of slope| over the knots per unit length. Arguments: mesh r, length, seconds, seed. The runs in kinks.txt are
"16 48 8 1", "64 32 15 2", "256 32 40 3", "4096 12 75 5", "16384 8 80 6", "16384 8 80 7". The runs with r = 1024 quoted
in ../../notes/limit-constants.md used "1024 24 60 2" in single precision. r = 16384 has only 10 paths. "r=0" means r = 1/2.

Section 7 of notes/score-knots.md (density: normal, mean 1/2, sd 0.15, cut to [0,1]; share eps = 0.1):
phi_fine.cpp  phi(r) at 44 values of r in [0.1,150] without end effects (g++ -O3 -march=native -ffast-math -fopenmp; one minute;
              phi_fine.txt has r, phi, SE); phifun.py interpolates it and gives the limits R(lambda,rho)
limits.py     deterministic placements: limits, means for fixed n and for a Poisson number of observations, and the least loss
              over 16 shifts of the uniform grid on the same sample (python3 limits.py, 90 seconds; results in limits.txt)
rules.py      the rules with a pilot from the same sample against the uniform grid and the known density (python3 rules.py, about
              9 minutes on 4 cores; results in rules.txt). Weights with the pilot cut at 0.02 and at 2T^(-1/2)

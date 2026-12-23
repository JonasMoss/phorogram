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

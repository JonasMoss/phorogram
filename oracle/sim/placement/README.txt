phi.cpp       least cost per unit length in the Gaussian model on a mesh with r cells per unit (phi.txt: r, mean, SE, bins per unit)
placement.py  limiting risk of nonuniform grids for four densities, from phi.txt (run in this folder, a few minutes)
cusps.py      risk of the best linear spline against the limiting oracle risk, for cusps 1-|x|^a
fitted.cpp    same samples: risk of the best dyadic spline, of the histogram fitted to it and of the oracle histogram
              (g++ -O3 -march=native -ffast-math; ./fitted <normal|alpha> <n> <samples>; results in fitted.txt)
score.py      the tail formula c(G/T)^(-1/2) E|score|^(2/3)^(3/2) for the excess risk of a grid (results in score.txt)

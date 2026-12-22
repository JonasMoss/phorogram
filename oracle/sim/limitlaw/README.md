Bin counts of fits to a pilot, exact-knot solver. Used in notes/asymmetric-kernels.md, section 6.

    g++ -O3 -fopenmp asym.cpp -o asym
    ./asym run uniform 4000 24 7 0.05            # Gaussian pilot, reflected, b = 0.05
    BETA=1 ./asym run uniform 4000 24 7 0.05     # beta kernel, h = 0.05

Files `g_n_h.csv` (reflected) and `b_n_h.csv` (beta) use the same samples. Seed 7.

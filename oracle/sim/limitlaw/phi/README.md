Simulation of the function Phi, used in notes/phi-values.md. All tables are in `tables.txt`.

    bash run.sh 3 && python3 analyze.py       # local model and real densities, about 50 minutes on 3 threads
    bash confirm.sh 3 && python3 confirm.py   # Phi_N(0.1) against Phi_N(0) on a fresh seed

`fits.tar.gz` holds the raw fits (out/, out2/). Unpack it to run the two Python scripts without simulating.

`dip/`: the limiting Brownian problem itself on a lattice, bandwidth one, all s on the same noise.

    g++ -O3 -march=native -ffast-math phi_lattice.cpp -o phi_lattice && ./run.sh && python3 dip.py   # about 10 minutes on 4 cores

Arguments: points per unit, log2(steps), repetitions, seed, longest bin, values of s. Columns as in ../strict.
The column "bins" is the number of lattice knots. It does not converge with this normalization and is not an estimate of Phi.

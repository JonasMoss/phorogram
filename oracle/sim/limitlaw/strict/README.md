Lattice simulations for notes/strict-excess.md, exact dynamic programming, all bandwidths on the same noise.

    g++ -O3 -march=native psi2.cpp -o psi2    # args: points per unit, log2(steps), repetitions, seed, longest bin, bandwidths (0 = oracle)
    g++ -O3 -march=native fr.cpp -o fr        # same, with data curvatures in place of bandwidths

    python3 an.py  psi_m200.txt.gz            # psi(B)/kappa - 1
    python3 an.py  psi_m50.txt.gz             # large B
    python3 anf.py mismatch_m50.txt.gz        # f'(1), f''(1), A
    python3 an2.py                            # sum rules and the formula for psi'

Columns 1 to 10 of the outputs: repetition, B (or r), length, bins, sign changes of X, density with half-width 0.05, 0.1, 0.2, mean of X, longest bin.
`psi_m200` and `psi_m50` are from an earlier version of psi2.cpp that printed only these ten columns.

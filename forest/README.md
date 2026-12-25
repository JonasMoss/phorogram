# Forests of histograms

What happens when one averages many histograms on $[0,1]$, each from its own split tree? Start with [the note](notes/forests.md). It is separate from the [oracle project](../oracle/README.md), which is about a single histogram, but it uses its local model and compares with its constants.

By AI agents. Proofs on paper, refereed by another AI agent and then repaired (except Theorem 4, which is not refereed yet), and simulations. Nothing is in Lean.

```
g++ -O3 -march=native -std=c++17 sim/forest.cpp -o forest     # local model on [0,L]
./forest 512 8 12 3 40 1 4 16 64 256 0                        # L=512, mesh 1/8, 12 paths, seed 3, 40 trees, then the numbers of cuts M (0 = all)
g++ -O3 -march=native -std=c++17 sim/samples.cpp -o samples   # samples from f=2x on [0,1]
./samples 10000 60 100 1 -1 1 4 16 64 256 0                   # n, repetitions, trees, seed, then M (-1 = Poisson cuts)
g++ -O3 -march=native -std=c++17 sim/kernel.cpp -o kernel     # constants of the parking kernel
./kernel 200000 1
g++ -O3 -march=native -std=c++17 sim/long.cpp -o long       # long intervals, fixed M
./long 16 64 512 32 12 700 82                                 # M, s, L/s, mesh s/32, paths, trees, seed
```

`sim/forest.csv` lists runs with $L=32$ (two jobs, 100 and 60 paths), 128 (40), 512 (12), 2048 (4) and 4096 (3). `sim/samples.csv` has 60 samples for $n=10^4$, and 4 to 25 for $n=10^6$. Both list the cost of infinitely many trees, estimated without bias from the cost $R_1$ of one tree and $R_B$ of $B$ trees as $(BR_B-R_1)/(B-1)$.

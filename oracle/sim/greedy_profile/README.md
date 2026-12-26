# Harmonics of the greedy profile

For [the note on constancy](../../notes/greedy-profile-constancy.md). Local model, no samples.

```
g++ -Ofast -march=native -o profile profile.cpp
./profile 64 1 1 1024 90 11 0 .01 .03 .06 .1 .15 .25 .5 2   # price.csv
./profile 64 1 1 1024 1500 101 0                            # mesh64.csv
./profile 64 3 4 1024 1200 102 0                            # nested.csv, meshes 64, 256, 1024
./profile 64 2 16 1024 1500 103 0                           # paired.csv, meshes 64, 1024
python3 combine.py > combined.txt
python3 middle.py > middle.txt
```

Arguments: coarsest mesh (cells per unit), number of meshes, ratio, base length, seconds, seed, prices. The runs stop after a time, not after a number of paths, so another machine gives other digits. `paths` in the csv is the number reached. All coefficients and errors in the csv are in units of 1e-6, errors are one standard error. `diff_` columns are the paired difference to the next coarser mesh. The header lines were added afterwards.

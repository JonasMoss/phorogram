# Cuts near the middle only

For [the note](../../notes/window-cuts.md). Local model.

```
g++ -O3 -march=native -std=c++17 window.cpp -o window
./window 32 400 1 32; ./window 45.2548 300 2 32; ./window 32 120 3 128          # long.txt
./window 4 22000 $seed 32 .0009765625 .00390625 .015625                        # short.txt, seeds 1 to 4
```

Arguments: length, paths, seed, grid points on each side of the middle, window sizes. The slopes in the first line of each run are those of the theorem, without the correction for the grid.

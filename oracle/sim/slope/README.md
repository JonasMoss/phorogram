# What a wrong slope costs

Used in [knot-density-slope.md](../../notes/knot-density-slope.md). Compile with `g++ -O3 -march=native -ffast-math x.cpp`. Every run takes less than two minutes.

* `slope.cpp`, `limits.cpp`: Brownian model with slope 1. The partition is chosen with another slope or with a slope fitted on blocks, and pays the true loss. Arguments: mesh, length, paths, seed, longest bin. Same program, other lists of slopes. Output: `model.txt`.
* `gcm.cpp`: loss of the greatest convex minorant in the same model. Arguments: mesh, length, paths, seed. Output: `gcm.txt`. "Interior" leaves out 10 units at each end.
* `rule.cpp`: samples from the two densities of [sim/penalized](https://github.com/JonasMoss/phorogram/tree/claude/optimistic-brown-l8xkws/oracle/sim/penalized). Arguments: density, n, grid, samples, seed: 1000, 1000, 150, 1 and 10000, 3000, 40, 2. Output: `rule.txt`.
* `necessary/gap.cpp`: the least total excess of one histogram for two slopes, for [slope-necessary.md](../../notes/slope-necessary.md). Arguments: mesh, length, longest bin, seed, true slope. The tables there use 128, 1500, 10, seeds 1 to 4, 1 and 16, 4000, 5 to 160, seeds 1 to 4, 0.
* [line](line/README.md): the rule on the whole line, eleven laws, seven bandwidths.

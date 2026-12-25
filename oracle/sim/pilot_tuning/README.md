# Should a pilot be tuned for its slope?

*By an AI agent. Used in section 6 of [implied-pilots.md](../../notes/implied-pilots.md), which has the conclusions.* Kept as it was run, not tidied.

**Families:** K reflected Gaussian kernel, L Gaussian kernel with linear boundary correction, S linear splines, C cosines, Q cosines with $1,x,x^2$, P Legendre. **Densities:** set A (10, used for exploration) and set B (8 more). All methods see the same samples.
**Design:** [design.txt](design.txt), with the additions made on the way and what had been seen by then.

| Program | What | Output |
|---|---|---|
| `sim.cpp`, `run.sh` | exploration on A | |
| `sim2.cpp`, `run2.sh` | fresh samples, A and B: best levels for each criterion, families, rules | `tab1_out.txt`, `ana_confirm.txt`, `feas_confirm.txt` |
| `sim3.cpp`, `run3.sh` | fresh samples: the pool of [sim/pools](../pools/README.md) and changes to it, levels in powers of two | `pools_out.txt` |

Compile with `g++ -O3 -march=native -ffast-math -fopenmp`, make a directory `out`, and run `run*.sh SET SEED TAG`. The analysis scripts read `out/`, with the tags `y` (`tab1.py`) and `w` (`pools.py`). The runs take about 15, 20 and 9 minutes on 2 threads.

Not reproducible from here: the ratios of (2) and (3) to the observed excess in their summary form, the cost of the noise of CV, and the loss of L against K at $n=100$ came from short scripts that were not kept. The numbers behind the first are in part 2b of `ana_confirm.txt`.
The mesh of 4096 cells is coarse for the narrowest peaks at $n=10^5$.

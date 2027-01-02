# Evidence for the spline outline

*Written by AI agents on 2 January 2027. No human has read these reports, and none of the proofs has been refereed.
They were written independently and quickly, so they disagree in places. Where they do, the [outline](../outline.md) takes the later or more precise number.*

| Report | Question | Code and data |
|:--|:--|:--|
| [Theory](theory.md) | How many knots does hindsight need, and where do they go? | [theory-sim](theory-sim) |
| [Simulation](hindsight/results.md) | The loss with hindsight against the number of knots, in the local model | [hindsight](hindsight) |
| [Transfer](transfer.md) | Which results for histograms carry over, and which step breaks? | [transfer](transfer) |
| [Literature](literature.md) | What is known about optimal and fitted knots? | |
| [Review](review.md) | Do the claims of the present spline draft hold up? | [review](review) |
| Equal against graded knots | Mean loss at poles and at a zero, with $f$ known | [poles.py](poles.py), [output](poles.txt) |

* **Agarwal and Studden (1980)** was read after the literature report was written. Their Theorem 3.1 has the risk formula of the
  spline draft for regression, with the same constant, for $f^{(s)}$ continuous and a fixed positive continuous density of knots.
  The knots for a given design follow by minimizing it, which they do not state.
* **Raw paths** of the simulation (3 MB) are not kept. The scripts `run.sh` to `run4.sh` in `hindsight` make them again after
  `disc.cpp`, `cont.cpp` and `cv.cpp` are compiled to programs of the same names.
* **poles.py** needs numpy. Run `python3 poles.py -.2` for $f\propto x^{-0.2}$. Equal grids with more than 800 cells are extrapolated.

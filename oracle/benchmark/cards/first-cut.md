# `first-cut`

* **Question.** What if the first cut shows almost nothing, but two cuts show nearly everything?
* **Factor.** $r$: the share of the bias of one bin that the best cut removes, over the share that the best two cuts remove. Both are for $f$ itself.
* **Families.** `bump`: a raised cosine with mass $0.008$ and width $0.06$ on a uniform density, $r=0.05,0.1,0.2,0.4,0.6,0.8$. `ripple`: a triangle up and a triangle down, each of width $0.015$ and height $\frac12$, $r=0.06,0.1,0.2,0.35,0.5$. The dial is the place, between the middle and the end.
  A ripple cannot go much beyond $r=0.5$, since one cut never isolates both triangles.
* **Held fixed.** Everything that does not see the place. $J$, $\Theta$, $F$, $u$, $\rho$ and $B$ do not move at all in either family.
* **Control.** A wide symmetric valley with $r=0.4$. Two cuts remove only $2.5$ times as much as one.
* **Range of $n$.** $10^3$ to $10^5$. Below that no cut pays, and above that the first cut pays too.
* **Why.** Let a bump of mass $m$ have its left edge at $x$. A cut at $x$ removes the bias $\frac{m^2x}{1-x}$ and costs about $\frac1n$. So in the middle it pays only for $n\gtrsim m^{-2}\approx16\,000$, however narrow the bump is. Two cuts pay much earlier, since they remove about $m^2$ over the width (**Paper**, by hand, not refereed).
* **Expected.** Greedy cuts with $f$ known that stop when no cut lowers the mean loss have the following loss over $V_n$ (**Computer-assisted**: `python3 series/first_cut.py`).

  | | `bump` $r=0.05$ | $0.1$ | $0.2$ | $0.4$ | $0.8$ | `ripple` $0.06$ | $0.1$ | $0.2$ | $0.35$ | Valley |
  |:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
  | $n=10^{3.5}$ | 1.83 | 1.83 | 1.83 | 1.06 | 1.00 | 1.75 | 1.75 | 1.75 | 1.01 | 1.04 |
  | $n=10^4$ | 4.20 | 1.21 | 1.20 | 1.16 | 1.03 | 3.70 | 1.08 | 1.08 | 1.07 | 1.04 |
  | $n=10^5$ | 1.10 | 1.10 | 1.08 | 1.05 | 1.06 | 1.08 | 1.08 | 1.08 | 1.06 | 1.05 |

  Greedy cuts that go on and stop at the best moment, $G_n$, lose at most 22 percent at the $n$ of the report. So the trouble is the stopping and not the order of the cuts. It passes as $n$ grows: for each of these densities greedy splitting from one bin has the rate $n^{-2/3}$ ([Theorem 1 of the entry](../../entries/greedy.md#1-the-rate-from-one-bin), **Lean**, for its loss on the sample).
  That CART stops too early at the same $n$, if it stops at a small gain instead of pruning a full tree, is a **Conjecture**.
* **Should lose.** Trees that stop at a small gain, at small $r$. Trees that grow fully and prune later should not ([fitted trees](../../entries/fitted-trees.md#setting)).
* **Moves along.** $V_n$ falls by at most 12 percent towards the end, since a feature at the end needs one edge less. The flat mass is $0.93$ and $0.97$, and $F$ is large, so equal bins lose for that reason at every level. $D_n$ jumps with the place, by a factor of up to $1.35$.

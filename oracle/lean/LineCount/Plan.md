# Rows 1b and 1c on the line and the half-line in Lean

*By an AI agent. All parts are proved. The theorems are in `Main.lean`.*

$J$ is $\mathbb R$ or $[0,\infty)$, and $f$ is zero outside $J$ (`H1On J f`). Fits have all bins in $J$. `NearIn J f X τ B`: the loss of $B$ is within $\tau$ of the least loss. `Tame f`: monotone tails and a finite moment of some positive order.

**Theorem.** With $I=\int(f|f'|)^{1/3}$, which is finite and positive: for every $\varepsilon>0$, with probability tending to one there is a $\tau>0$ such that all $B$ with loss within $\tau$ of the least loss have
$|m/n^{2/3}-\texttt{countC}\cdot I|\le\varepsilon$ and $\sum_k|D_k/m-\text{Borel}(k)|\le\varepsilon$. The tolerance $\tau$ depends on the sample. This covers `lineCounts`, `leastCount` and `greatestCount`.

| File | Content | Lines |
|---|---|---|
| `Basic` | definitions: $J$, fits in $J$, near fits, `H1On`, `Tame`, `CountLaw` | 63 |
| `Contacts` | contact pieces for partitions near optimal only between two knots | 312 |
| `Deficit` | up-crossings minus occupied bins is at most $\varepsilon n^{2/3}$ for such partitions | 230 |
| `UnitLaw` | count and contents on $[0,1]$ for such partitions | 76 |
| `Fits` | exchange of the bins between two knots; the cost of one more knot; numbers of bins | 240 |
| `Scale` | a window of the line as $[0,1]$: density, loss, integral of the rate | 131 |
| `Events` | events up to outer probability $\delta$; transfer to the observations of a window | 247 |
| `Cut` | one more knot at a fixed point costs at most $\kappa n^{-2/3}$ | 378 |
| `Ends` | knots close to the ends of $[0,1]$; small excess for a pilot close to the density | 116 |
| `Image` | the bins of a window as a partition of $[0,1]$ | 138 |
| `Window` | the law in a window, up to the bins that meet its complement | 377 |
| `Modulus` | $\mathbb E\sup k(\text{count error})^2/\text{length}\le Ck^{1/3}$ over intervals of length at least $k^{-2/3}/2$ | 235 |
| `Mesh` | comparison partition for a monotone density with values in $[1/2,2]$ | 408 |
| `PieceCount` | deterministic bound for the bins that meet an interval | 208 |
| `FlatPiece` | at most $C(nq)^{2/3}$ bins in mean if $f$ is monotone and changes by a factor of at most 2 | 334 |
| `Levels` | the tails cut where $f$ is halved; $\sum q_k^{2/3}$ is small | 339 |
| `Exhaust` | good windows that exhaust $J$ | 175 |
| `Main` | the integral is finite and positive, count, contents, line and half-line | 374 |

Total 4381 lines. The estimate before the proofs was 3700.

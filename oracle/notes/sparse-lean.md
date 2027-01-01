# The sparse law: best histograms far out follow a greedy rule

**Status.** **Lean**: `sparse_law` in [SparseMain.lean](../lean/TameBins/SparseMain.lean), without hypotheses beyond those below. The parts are stated in [SparseInterface.lean](../lean/TameBins/SparseInterface.lean). This note gives the idea of each step, under the lemma names used in the Lean files, and the simulations. The full written proof is in the [old version](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/sparse-lean.md). AI agents refereed it ([sections 1 to 3](../reviews/sparse-lean-referee-a.md), [sections 1, 4, 5, 6](../reviews/sparse-lean-referee-b.md)). No human has read it.

## 1. Statement and idea

Let $\gamma=\frac{\sqrt e}2$ and let $q_k$ be the sparse law (`sparse k`), so $\sum_{k\ge1}q_k=1$ and $\sum_kkq_k=1/\gamma$. Let `farMass`$(n)$ be the mass of $\{x:n\,d(x)f(x)\le1\}$, where $d(x)$ is the distance to $0$ and to the poles of $f$.

> **Theorem.** Let $f$ satisfy `Shape` and `LogShape`, let $D$ be a closed interval that contains the support, and let `index f = 1`. For every $\epsilon_0>0$, with a probability that tends to one, `best f D X` is not empty and all its lists $c$ satisfy
> $$\Bigl|\frac{|c|}{n\,\mathrm{farMass}(n)}-\gamma\Bigr|\le\epsilon_0,\qquad\sum_{k\ge1}|\mathrm{share}_k(c)-q_k|\le\epsilon_0 .$$

**Idea.** Far out in the heaviest ends measure places by $V$, which is $n$ times the mass from the start of the region. The observations are then points of density one on $(0,Y)$, and the distance $t$ from the origin or the pole grows at least like $e^{V/\delta}$, with $\delta$ as small as we like. A bin with $c$ observations and $V$-length $y$ contributes the cost $c(c-2y)$ over its length (2.1). Two comparisons say everything.

* **It does not end a bin late** (Lemma D2). If the count $c$ since a knot satisfies $1\le c\le2\times$ ($V$-length), up to a small margin, the bin must end soon.
* **It does not end a bin early** (Lemma D3). No bin has a count above $2\times$ ($V$-length) by more than a small margin.

So the bins follow the greedy rule (`IsBin`): end the bin at the first place with $1\le c\le2\times$ ($V$-length). This can only go wrong if some observation is almost exactly at a half integer distance from an earlier one, which is a rare event for pairs of observations.

The constants are chosen in the order $\epsilon$; $B,G,M,T,K$ (length of a block and its guards); the separation $\mu_0$; the tolerance $\nu$ in place; the margin $\mu$; $\delta$; and then $n\to\infty$. (1.1) and (1.2) are the conditions on $\delta$.

## 2. Setting

* **S1** (`ae_links`). Almost surely best histograms exist, and each list of best contents belongs to a $\tau$-near fit for every $\tau>0$. A fit is not $\tau$-near if a change between two of its knots lowers the cost by more than $n^2\tau$.
* **S2, S2'** (reflection). A near fit of $X$ gives a near fit of $-X$ with the same sets of observations in the bins. The bins are half open, so the knots are moved by a small $\eta$.
* **S3** (growth). In the region, $t(x')\ge t(x)e^{(V(x')-V(x))/\delta}$. This and that $f$ is a density is all that section 3 uses. $n\,tf$ need not be monotone.
* **S4** (greedy bins). If a greedy bin from $s$ to $t$ has $c$ points, then $t=s+\frac c2$, or $c=1$ and $t$ is the first point after $s$. For $1\le k<c$ the interval $(s,s+\frac k2]$ has at least $k+1$ points.

## 3. Deterministic lemmas

Let $\#I$ be the number of observations with $V(X_i)\in I$. Block $j$ is $[jT,(j+1)T)$. It is *good* if

* (G1) some gap $(x,x+G)$ near its start is empty, and $\#[a,x]\le\frac32(x-a)+B$ for all $a\in[0,x]$,
* (G2) its second and its third quarter have observations,
* (G3) $\#[b,b+u]\le K+2u$ for all $u\ge0$, with $b=jT$,
* (G4) no two observations in $[b,b+2T]$ have a distance within $\mu_0$ of a multiple of $\frac12$.

$\tau_j$ is the first observation after the gap. **Assumption (H)** ((3.1) to (3.3)): all counts are right up to an error $E$ small against $Y$, $n$ is large, and $P$ is a $\tau_*$-near fit.

* **D1.** No bin from outside reaches deep into the region. *Idea.* Such a bin is very long, so its part near the start of the region is worth more alone.
* **D2, D3.** The two comparisons above. Cut a bin at the place $w$, or join it with the next ones.
* **D4.** Under (H) both rules hold in a window with (G3).
* **D5** (common knots). In a good block $P$ and the greedy rule both have a knot at $\tau_j$. *Idea.* By (G1) the count before the gap is at most $\frac32$ times the length, so a bin that is open in the gap must end there. The first observation after the gap is then alone in its bin.
* **D6** (one greedy step). If $P$ and the greedy rule have a common knot, then they have the same next bin, and the error in place grows by at most $2\nu$.
* **D7** (matching). Between $\tau_j$ and $\tau_{j+1}$, in good blocks $j,j+1$, the two families of bins have the same observations.
* **D8** (count). Let $P_k$ and $g_k$ be the numbers of bins of $P$ and of greedy bins with $k$ observations. Then $\sum_k|P_k-g_k|$ is at most twice the number of observations that are not in a calm block. Block $j$ is calm if $j-1,j,j+1$ are good and not near the ends of the region.

## 4. Probability

* **P2.** A block is bad with probability at most $\beta=36(\frac23)^{B/2}+2e^{-T/4}+9\cdot2^{-K}+27T^2\mu_0\le\frac{\epsilon^4}6$. All bounds are for fixed $n$, by the product formula $\mathbb E\prod g(X_i)\le\exp(n\,\mathbb E(g(X_1)-1))$.
* **P3.** So blocks that are not calm contain few observations.
* **P4.** All counts are right up to $4n^{2/3}$.
* **P5** (from fixed $n$ to exponential gaps). For $0<T'\le\min(\frac n2,Y)$ and **any** property $p$ of sets of real numbers, in outer measures,
$$
\Pr\bigl(p(\{V(X_i)\}\cap(0,T'])\bigr)\le C_0\;\mathtt{gapLaw}\{w:\ p(\mathtt{points}\,w\cap(0,T'])\}.
$$
*Idea.* Given their number, the points are uniform in both cases, and the ratio of the two laws of the number is bounded (`poisson_atom_bounds`).
* **P6, P7.** The greedy rule on exponential gaps has the law of large numbers with $\gamma$ and $q_k$ (`gapLaw_typical`). With P5 and D8 this gives the claim for one end.

## 5. Analysis

Near each end (at $\pm\infty$, or at one side of a pole) let $u=|\log t|$ and $\psi(u)=tf$. So $\psi\,du$ is the law of $X$ near the end.

* **A1, A2.** $-u\psi'/\psi$ has a limit $p\in[1,\infty]$, by `LogShape`. So $u^\alpha\psi$ decreases for $\alpha<p$ and increases for $\alpha>p$, far out.
* **A3.** If the index is one, then $p=1$ for some end.
* **A4.** Let $n\psi(u_\lambda)=\lambda$ and $Y_\lambda=n\int_{u_\lambda}^\infty\psi$ at an end with $p=1$. Then $Y_\lambda/n\to0$, $u_\lambda/Y_\lambda\to0$, $Y_\lambda\ge n^{1-\zeta}$ for every $\zeta>0$ and large $n$, $Y_{\lambda'}/Y_\lambda\to1$, and the sum of $(n\psi)^{2/3}$ over the dyadic shells before $u_\lambda$ is at most $10\lambda^{2/3}u_\lambda$.
* **A5.** So $n\,$`farMass`$(n)$ is asymptotically the sum of the $Y_\delta$ over the ends with $p=1$, for each fixed $\delta$.
* **A6.** The number of bins that meet the complement of the far regions has a mean of smaller order. *Idea.* Use `few_goal` on dyadic shells. For ends with $1<p\le\frac32$ the bounds cannot be summed over all shells. Stop at $u=n^{1/6}$ and count the observations beyond.

## 6. The end of the proof

Apply section 4 to each end with $p=1$, after a reflection where needed. By A6 few bins meet the rest. A bin that meets two regions contains all points between them, so there are at most $N-1$ of these for $N$ regions. Add up, and use A5. $\square$

## 7. Simulations

The optimizer is a shortest path over the observations with both counts. Here $n\,tf\equiv\delta$, so $t=e^{V/\delta}$.

| What | Result |
|---|---|
| Greedy bins per unit of length, exponential gaps, $1.2\cdot10^6$ units | $0.8240\pm0.0007$, predicted $0.8244$ |
| Shares for $k\le5$, fixed $n=2\cdot10^5$, $Y=4000$, 12 samples | $0.910,0.046,0.019,0.010,0.005$, predicted $0.910,0.046,0.019,0.010,0.006$ |
| Share of the greedy bins that are bins of the best fit, $\delta=0.3,0.1,0.03,0.01$, coarse grid | $0.83,0.95,0.985,0.990$ |
| Complete agreement on $(0,12)$ if observations keep $8\delta$ off half integer distances, $\delta=0.003,0.0015$, fine grid | all 23 samples. The ends differ by at most $3\delta$ |
| The same without the separation | 153 of 157 samples |
| Common knot with $B=1$, $G=4$, the left part conditioned on the guard | forced in all 165 cases with $\delta\le0.03$. It failed in 8 of 85 cases with $\delta=0.1$ |
| $u_\delta/Y$ for $\psi=\frac1{u\log^2u}$, $\delta=0.1$, $n=10^{20},10^{60},10^{200}$ | $0.24,0.077,0.022$ |

Two warnings. The best end of a bin is about $\delta$ after the greedy end, and these delays add up from bin to bin, so a coarse grid shows wrong disagreements. And the last row shows that the limit is far away for real sample sizes.

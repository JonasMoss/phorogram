# How much does the starting partition matter?

The most useful distinction is between *risk of a single tree* and *how much its cuts can help another tree*. The latter can depend greatly on initialization even if all individual expected risks happen to agree. [The pooled oracle result](greedy-many.md) addresses the second question.

Here is a deterministic model that already contains the odd parts, a sharp two-grid inequality and the many-start criterion. It uses exact masses and a common resolution. The proofs about observations are separate. The discrete parts of Sections 1–2 have been checked in Lean. Section 3 is a paper argument and gives an elementary alternative to the Fourier step in the [statistical upper bound](greedy-many-theory.md).

## 1. Why odd parts?

Take the affine density $f(x)=1+b(x-1/2)$ with $0<|b|\le 2$. Give each bin its **population** mass. The best constant is the line's value at the bin midpoint, so width $w$ costs $b^2 w^3/12$ in integrated squared error. A cut at fraction $t$ saves $b^2 w^3 t(1-t)/4$. Every optimal split is exactly at the midpoint.

Fix a common positive integer resolution $B$. Split every bin of width at least $2/B$, then stop. Starting from $1\le j\le B$ equal cells leaves
$$
 m_B(j)=j\,2^{\lfloor\log_2(B/j)\rfloor},\qquad B/2<m_B(j)\le B
$$
equal cells. Equivalently take the last nominal midpoint generation with at most $B$ bins. This is a **width** stopping rule. With exact masses, unrestricted positive-gain splitting would never stop.

| Start | Successive counts through $B=96$ | Final grid |
|---|---|---:|
| 1 | 1, 2, 4, 8, 16, 32, 64 | 64 |
| 2 | 2, 4, 8, 16, 32, 64 | 64 |
| 3 | 3, 6, 12, 24, 48, 96 | 96 |
| 5 | 5, 10, 20, 40, 80 | 80 |
| 6 | 6, 12, 24, 48, 96 | 96 |

Doubling a start just skips one generation. Conversely, equality at any generations requires $j2^u=k2^v$, so removing all factors of two must give the same integer. For any finite menu, the number of distinct grids at **every** such common resolution is exactly the number of distinct odd parts. The natural scale in the statistical model is $B\approx n^{1/3}/L$ for a large fixed $L$, and a nominal parent then has rescaled width in $[L,2L)$.

## 2. A sharp quarter for any two different grids

For any two distinct resulting counts $m<k$ let $d=\gcd(m,k)$. For the population fit on the union of their knots the fractional reduction in squared error relative to the **better** individual grid is exactly
$$
 \boxed{\quad \frac{E_k-E_{\rm union}}{E_k}
       =\frac{m^2-d^2}{2mk}\ \ge\ \frac14.\quad}
$$
Equality holds exactly at $k/m=3/2$. Two starts of the same odd part save precisely zero in this model.

**Smallest example.** At $B=3$ the first two starts both give halves. Start 3 gives thirds. The new cut at $1/2$ bisects the middle third, taking its cubed-width cost down to one quarter of its initial value. That third accounted for one third of the total. The saving is $(3/4)(1/3)=1/4$. The 64- and 96-bin example repeats this picture 32 times.

**Proof.** Divide by $d$ to get coprime counts $a=m/d<c=k/d<2a$ in each of the $d$ periods. Express lengths in units of $1/(dac)$. Each period has $c$ fine cells of width $a$ and $a$ coarse cells of width $c$. The coarse boundaries $ci$ for $i=0,\ldots,a-1$ hit distinct fine cells because $c>a$. Their offsets $ci\bmod a$ run once through $0,\ldots,a-1$ by coprimality. A zero offset saves nothing. Thus the sum saved per period in cubed-width units is
$$
 S=\sum_{r=0}^{a-1}\{a^3-r^3-(a-r)^3\}
   =3a\sum_{r=0}^{a-1}r(a-r)=\frac{a^4-a^2}{2}.
$$
Divide by $ca^3$ to obtain the formula. Since $a\ge 2$ and $c\le 2a-1$, we have $ac\le 2a^2-a\le 2a^2-2$. Equality throughout requires $a=2,c=3$.

There is an obvious price. The union can use $m+k-d$ cells. This is a comparison with the better single grid at a common stopping resolution, **without** equalizing the final number of bins. With known population masses the regular grid is optimal at a fixed count by convexity.

## 3. A geometric version of the many-start threshold

This section also explains why pooled **midpoints alone** suffice for the nominal coverage step even if all forced starting boundaries are erased.

Take $h$ distinct counts $m_i\in(B/2,B]$. For each, either use all ordinary grid sites or use only its cell midpoints. Include 0 and 1. For the resulting union let $\ell_s$ be the successive gaps. With $H_h=\sum_{q=1}^h 1/q$,
$$
 \boxed{\qquad
 \frac{B^2}{(1+hB)^2}
 \ \le\ B^2\sum_s \ell_s^3\
 \le\ \frac{16H_h+8/h}{h}.
 \qquad} \tag{1}
$$
Consequently $B^2\sum_s\ell_s^3\to0$ **if and only if** the number of distinct odd parts diverges. The middle quantity is the affine population error relative to a regular $B$-cell grid. It is also 12 times the mean squared distance of a uniform location to the union, in units of $1/B$, since each gap contributes $\ell_s^3/12$.

**An exact measure of overlap.** For an ordinary $m$-grid the signed error of its population fit divided by $b$ is the sawtooth
$$
 e_{m,0}(x)=\frac{1/2-\{mx\}}{m}.
$$
For a general shift replace $mx$ by $mx+\theta$ to define $e_{m,\theta}$. Use $\theta=1/2$ for the midpoint sites. Each function has slope $-1$ between its sites. For unshifted grids,
$$
 \int_0^1 e_{m,0}e_{k,0}=\frac{\gcd(m,k)^2}{12m^2k^2},\qquad
 \mathrm{Corr}(e_{m,0},e_{k,0})=\frac{\gcd(m,k)^2}{mk}.
$$
For arbitrary shifts the first right side bounds the absolute integral. Thus the correlation is 1 for identical grids and $1/6$ for 64 versus 96.

To see this, reduce by $d=\gcd(m,k)$, with $m=da,k=dc$. For uniform $x$, write $\{dx\}=(I+U)/(ac)$ where $I$ is uniform on the $ac$ integers from 0 and $U$ independently uniform on $[0,1]$. Conditional on $U$, the residues of $I$ modulo $a,c$ are independent uniform by the Chinese remainder theorem. The first sawtooth uses the residue modulo $c$, the second modulo $a$. For the first, averaging over that residue gives
$$
 E[e_{m,\theta}(x)\mid U]
   =\frac{1/2-\{U+c\theta\}}{mc}.
$$
Indeed the $c$ fractional parts form an equally spaced array starting at $\{U+c\theta\}/c$. The other conditional mean is $(1/2-\{U+a\phi\})/(ka)$. Their product integrates to $1/(12mc\,ka)$ for zero shifts and has absolute integral at most that by Cauchy–Schwarz. This includes equal counts.

**From overlap to gaps.** The average $\bar e$ of the $h$ sawteeth has slope $-1$ on each gap. An affine function of slope $-1$ on a gap of length $\ell$ has squared integral at least $\ell^3/12$, regardless of its intercept. Hence
$$
 B^2\sum_s\ell_s^3
 \le 12B^2\int\bar e^2
 \le \frac4{h^2}\sum_{i,j}\frac{\gcd(m_i,m_j)^2}{m_im_j}.
$$
Fix a row $m=m_i$ and group entries $k=m_j$ by $q=m/\gcd(m,k)$. A fixed $q$ allows at most $2q$ distinct multiples of $m/q$ up to $B$, and each summand is at most $2/q^2$. For $q\le h$ this costs at most $4H_h$ in the row. All $q>h$ together cost at most $2/h$ since there are just $h$ entries. This proves the upper bound. There are at most $1+hB$ gaps, giving the lower bound by Jensen.

**Use in the empirical proof.** At a fixed large scale $L$ take $B=\lfloor T/L\rfloor$, $T=n^{1/3}$. For a nonintegral $T/L$ the counts still fall in $(B/2,B]$ by integrality. Use just the nominal midpoints. By (1) the fraction of locations further than $r/2$ from all these points and endpoints in $t=Tx$ units is at most
$$
 \frac{(T/B)^2}{3r^2}\,\frac{16H_h+8/h}{h}.
$$
This goes to zero for fixed $L,r$ and growing $h$. Thus the elementary proof supplies the qualitative coverage needed in [Section 2 of the upper bound](greedy-many-theory.md#2-different-odd-parts-fill-the-gaps). Its constants and logarithm are worse than the direct Fourier estimate. All subsequent steps involving displaced splits, tail control and empirical losses remain necessary. In particular, the population quarter is **not** an empirical MISE guarantee.

## 4. Related terminology and the scope of the claim

* **Sensitivity to initialization** and **path dependence** describe the broad observation. A **multistart** method tries several initializations. Keeping the best complete solution differs from optimizing over their component parts.
* The latter is closely related to **generate-and-solve**. See [Blum, Pinacho, López-Ibáñez and Lozano (2016), *Construct, Merge, Solve & Adapt*](https://doi.org/10.1016/j.cor.2015.10.014). Our construction is a single round with deterministic starts and no feedback or aging of candidates.
* For statisticians, [Scott (1985), *Averaged Shifted Histograms*](https://doi.org/10.1214/aos/1176349654) is a useful comparison. Scott varies the origin and averages densities. Here we vary the initial number of bins on the same data and fit one empirical histogram from the union of their cuts. [Breiman (1996), *Bagging Predictors*](https://doi.org/10.1007/BF00058655) discusses exploiting instability under resampling. Our diversity can arise with every observation held fixed.
* **Kakutani refinement** is a related mathematical search term. Consider the special rule that simultaneously bisects all currently longest pieces of a partition. Within each original piece, descendants have equal lengths and the counts are powers of two. If the fraction of final cells descending from each original piece converges to its length, the ratio of the two descendant counts for any pair must converge to the ratio of the original lengths. A converging sequence of powers of two with positive finite limit is eventually constant. Thus those lengths must be in power-of-two ratios. Conversely in this case the pieces synchronize after finitely many longest-first generations. This is a separate elementary observation about deterministic refinement of an initially unequal partition. It illustrates the arithmetic, without implying any empirical risk result. A related literature lead is Aistleitner and Hofer on generalized Kakutani partitions.

This is orientation, not a novelty review. Publisher and bibliographic search endpoints were inaccessible. The CMSA abstract and Scott citation were cross-checked via public bibliographies. The Kakutani lead needs a primary-source check. No claim of priority for the statistical criterion is made.

## 5. Formalization status

[Starts.lean](../lean/Greedy/Starts.lean) proves the odd-part factorization, common generation equivalence, unique representative in a band and equality of distinct counts for any finite list of starts. [Pooling.lean](../lean/Greedy/Pooling.lean) proves the cell-index and residue claims, cubed-width split identity, exact summed saving and sharp quarter including equality. [Check.lean](../lean/Greedy/Check.lean) composes the proofs. The latter inequality concerns the discrete sum of split savings over repeated common periods. The reduction of the integral on the geometric union to that sum is on paper. The files depend on Lean's standard library only. They leave the project's build roots untouched.

From the repository root with the pinned Lean on PATH run

```sh
set -eu
out=$(mktemp -d)
mkdir "$out/Greedy"
lean -R oracle/lean -o "$out/Greedy/Starts.olean" oracle/lean/Greedy/Starts.lean
lean -R oracle/lean -o "$out/Greedy/Pooling.olean" oracle/lean/Greedy/Pooling.lean
LEAN_PATH="$out" lean -R oracle/lean oracle/lean/Greedy/Check.lean
```

The next natural target is inequality (1), using the elementary covariance calculation above or the earlier tent-function proof. For the statistical theorem one can then separate three tasks.

1. Turn average coverage plus a moment bound on the distance to the nearest retained site into a comparison with the established sharp grid risk. This lemma can be stated for any random candidate set.
2. Verify these hypotheses for the balanced early-stopped trees, using the midpoint displacement inequality, deterministic-window count moments and the first tree's gap bound. For distinct odd starts, necessity in this version follows from the existing bin-budget theorem.
3. The stronger [missing-cut lower bound](greedy-finite-gap.md) for boundedly many odd parts, including complete trees and arbitrarily many repeated doublings, is in Lean for lists fixed before the data ([`few_starts`](../lean/Greedy/FewTheorem.lean)). Uniformity over lists chosen from the data is not. Bin counts alone cannot do this step.

Neither the entrance from infinity nor uniqueness of the AMISE constant of a single tree is a prerequisite for this sequence.

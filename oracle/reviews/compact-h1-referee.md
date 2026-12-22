# Referee report on `compact-h1-counts.md`

Read against the [draft](../note/count-growth.tex), its [audit](../note/count-audit.tex), the [Lean scope](../COUNT-LEAN.md) and [general-densities.md](../notes/general-densities.md).

## Verdict

**The proof is correct as far as I can tell. I found no fatal error and no gap.** The issues below are minor: small statements to add, no changed estimates.

| Part | Verdict |
|---|---|
| §1 upper bound (1), and $\limsup\le CI$ | Correct |
| §2 exceptional-set estimate (2) | Correct, two small additions (issues 1, 2) |
| §3 lower bound $cI(f)n^{2/3}$, tolerance $c_fn^{-3}$ | Correct, two small additions (issues 3, 4) |
| §4 bounded variation, compact interval | Correct |
| §4 whole line | Correct for $H^1(\mathbb R)$, wording of the sufficient condition (issue 5) |

This settles a point left open in general-densities.md: the lower bound without strict monotonicity (M), together with the $n^{-3}$ tolerance.
The hypotheses can also be weakened with one replaced step, see [below](#the-lower-bound-needs-no-global-hypothesis). That extension is mine and unrefereed.

## Issues

| # | Where | Severity | Issue and repair |
|---|---|---|---|
| 1 | §2, jump measure | Minor | The draft's Bernstein bound, as audited and as in Lean, is for integrands given on finitely many deterministic *intervals*. Here the integrand carries $\mathbf 1_D$ for a Borel set $D$. Repair: choose finite unions $D_k$ of intervals with $\lvert D\triangle D_k\rvert\to0$. Then $\Pr\{N(D\triangle D_k)>0\}\to0$ at fixed $\varepsilon$, so the bound passes to the limit. Or quote the exponential compensator for bounded predictable integrands |
| 2 | §2, localization | Minor | The tube lemma is for radii in $[\varepsilon,1]$, but the radii used are $C_RaL_a$ and $C_R\sqrt wL_a$. Say that $a_0\le a_0(R)$, so both are at most one. This fits the stated order $R$, $a_0$, $\delta$, $\varepsilon$ |
| 3 | §3, selection | Minor | Also ask $h_0<\operatorname{dist}(G,\{0,1\})$ and $h_0$ below a third of the distances between the classes. The text uses both without saying so |
| 4 | §3, blocks | Minor | State the full order once: crossing constants $(\eta_{\rm cr},\beta,p,B)$, then $\delta$ from (2) with $b=\beta/2$ and failure at most $p/2$, then $B_0,B_1,L_0,d,\rho,\gamma,\eta$, then classes and $h_0$, then $\kappa$, then $n$. $\delta$ is the exceptional fraction *after* rescaling, so it does not depend on $d$. This is why there is no circularity |
| 5 | §4, last condition | Minor | (i) On the line there are infinitely many $S$, each with its own admissible tolerance. Say that at a fixed sample only finitely many $S$ contain observations, so the limit in the tolerance can be taken inside the sum. (ii) The condition admits $f\notin L^2$ (Beta(0.3, 1)). Then the loss must be read as $\int H^2-2\int Hf$, as in general-densities.md |
| 6 | §3, key split | Minor | $\kappa$ must also satisfy $\kappa\le\beta/2$ and $\kappa<n$. The first gives the margins $a,b\ge\beta/(2nH_0)\ge\beta/(12nf_0)$. For $\lvert z\rvert\le\lvert D\rvert$ one may take $\kappa\le g_0\beta^2/(576f_0^2)$ |
| 7 | Notation | Minor | $\eta$, $\delta$, $D$, $M$, $q$ and $K$ each have two meanings ($D$ is a set and a chord gap, $\eta$ the slope error and the crossing constant) |

## What I rederived

### §1

* **Small variation.** $nwV^2\le a$ gives $(V/a)^2\le1/\lambda<1/4$, so $a/2\le f\le3a/2$. With $dz=nf\,dx$ the energy is $n\int(H-f)^2/f\le(2n/a)L$. Bias $wV^2$ and tolerance $a/n$ each cost at most $2$, and noise at most $C(\Delta W)^2/b$.
* **Data-dependent knots.** Correct. The energy budget is attached to a deterministic window $U$ through $\operatorname{osc}_U W$. It bounds all spans in $U$ with $b\ge s/2$ at once. No supremum over short spans is taken, which would have infinite mean.
* **Leaf count.** $\mathbb E[(1+2B_U)^{9/4}(\sum K_J^4)^{3/4}]\le(\mathbb E(1+2B_U)^9)^{1/4}(\mathbb E\sum K_J^4)^{3/4}$, so the $L^3$ norm at depth $i$ is $O(2^{i/4})$ against leaf size $\sqrt{s2^{-i}}$. The sum is geometric.
* **Maximum over windows.** $2^j$ windows cost $2^{j/3}$ in $L^3$ against $\sqrt{\lambda2^{-j}}$, leaving $2^{-j/6}$. Spans with $b<1$: $C(1+\lambda)^{1/3}$. Arbitrarily close knots are covered.
* **Subdivision.** A split parent has $\sqrt{\lambda_J}<n|J|V_J$. The generations sum to $CnwV/M$. With $M\asymp(nw^2V^2/q)^{1/3}$ both terms equal $n^{2/3}(wqV)^{1/3}$. The two extra bins per leaf are paid by $\sqrt{\lambda_J}>2$.
* **Conditioning.** Each leaf bound uses increments in the leaf only, and leaves have probability at most $1/2$.
* **Limsup.** Fixed partition first, then $n\to\infty$, then refinement. $\int(\bar f\,\overline{|f'|})^{1/2}\le\|f'\|_1^{1/2}$ gives uniform integrability.

### §2

* **(3).** The tent sums to exactly $4/\varepsilon$ over a lattice of step $\varepsilon$, so the value is at most $(4/\varepsilon)\max p_k$. The slope is $\varepsilon^{-2}[(p_{k+1}+p_{k+2})-(p_k+p_{k-1})]$ up to sign, a sum of first differences of order $\varepsilon^2/a^2$. The integer half-width matters, as the note says.
* **Localization, $Ca^3$.** At the threshold $C\,aL_a$ the Poisson exponential bound gives a power of $a$ as large as wanted, because $\varepsilon\le a$. The halving step is needed and correct: one half is large with probability $O(a^4)$, and the other still smooths to $C/a$. The bound is deterministic given the past value, so it holds for all $q$ at once.
* **Discarded cells.** A cell with $\operatorname{osc}u>r$ has energy above $r^2/w$. So at most $w/r^2$ cells are lost, of total length $w^2/r^2=a^{7/6}$, and they cost $a^{1/6}$.
* **Dictionary.** Retained cells lie in a tube of radius $C_R\sqrt wL_a$, hence number at most $C_Ra^{-5/6}L_a$. There are $O(a^{-5/3})$ cells and $O_R(a^{-13/12})$ values, so the logarithm of the cardinality is at most $C_Ra^{-5/6}L_a^2$.
* **Rounding.** $a^{-2}\cdot a^{13/12}\cdot aL_a=a^{1/12}L_a$.
* **Overlapping windows.** For $t$ in the $i$th interval of length $4a^2$ we have $t-4a^2\ge$ the start of interval $i-1$. So $X_i$ has mean zero given the end of interval $i-2$, and is known at the end of interval $i$. Each parity is a martingale difference sequence for *prescribed* cells and values.
  Only the choice from the list looks at the path, and the union bound covers it.
* **Self-normalized inequality.** $e^{y-y^2}\le1+y$ on $|y|\le1/2$ makes $\exp(\lambda\sum X_i-\lambda^2\sum X_i^2)$ a supermartingale. So the *observed* sum of squares is legitimate. With $v=C_RaL_a$, $A=Ca$ and $x=Ca^{-5/6}L_a^2$ the two terms are $a^{1/12}L_a^{3/2}$ and $a^{1/6}L_a^2$.
* **From $dt$ to jumps.** The integrand uses $Z_-$, its jumps are at most $2\varepsilon$ and its quadratic variation is $\varepsilon^2\int K^2\le C_R\varepsilon$. With the same $x$ the error is $\varepsilon^{1/12}L_\varepsilon$ up to logarithms. The omitted cells need $\varepsilon^2N(\text{cell})\le Cw$. Their Poisson means are of order $\varepsilon^{-1/3}$, so the union bound works.
* **Early times.** $\int_0^{4a^2}C(\varepsilon+\sqrt t)^{-1}dt\le Ca$ for both delays. The dyadic sum is $O(a_0)$.
* **Uniformity in $D$.** $D$ enters only as a factor in deterministic integrands and through $|D|$. All constants and failure probabilities are free of $D$. The supremum stays outside the probability, and that is all §3 needs, also when $D$ changes with $n$ and with the block.
* **Use with the crossing lemma.** A substantial jump has $-\varepsilon<Z_--u<-\beta\varepsilon$, so it is counted in $B_\varepsilon(D)$ if it lies in $D$. Thus $B_\varepsilon(D)\le\beta/2$ leaves at least $\beta/(2\varepsilon)$ outside $D$.

### §3

* **Selection.** The sets where (5) holds with $h_0=1/k$ increase to the whole class. $I<\infty$ and inner regularity give the finite choice.
* **Units.** $n g_0\ell^2/\sqrt M=1$, $ng_0^2\ell^3/f_0=1$, energy $n\int(H-f)^2/f$, jump $M^{-1/2}$. Total $|G|\sqrt M/\ell=n^{2/3}|G|(f_0g_0)^{1/3}$.
* **Kept blocks.** $F$ is bi-Lipschitz near $G$, so null sets and densities transfer. Blocks shrink in $F$-length, and the block containing a density point loses its bad fraction. Hence all but $o(|G|)$ is covered. Bad $t$-measure in a kept block is at most $\delta d$, which is $\delta$ after rescaling $[0,d]$.
* **Independence.** The crossing event, now intersected with the block's own $B_\varepsilon(D)$ event, uses only increments in $[0,d]$. Return, buffers and guards use disjoint increments. Thinning the blocks only increases distances, so the grouping still gives independent trials. They have different laws but a common lower bound on the success probability, which is enough for Chernoff.
  Guards live in the coordinate $t=nF/M$ and need no regularity of $f$ far from $G$.
* **Buffer knots.** The bin is shorter than $h_0/2$ and contains a buffer, so all of it is within $Cw$ and $h_0$ of $x_*$. (5) then gives a mean difference of at least $g_0w/2-C\eta g_0w$. One-sided control is enough, because only the two averages enter. The gain is at least $\frac34wD^2/(ab)\ge cL_0^3f_0/n$.
* **Comparison.** A piece of length $h$ has bias at most $C(g_0^2h^3+\eta^2g_0^2L_0^2\ell^2h)$. Summing in units $f_0/n$ gives the stated cost.
* **Key split.** This is the new idea and it is right. The first of the two observations is in $G$, so (5) holds on the *whole* bin around it, however irregular $f$ is there. For every cut $|\mu_b-\mu_a-f'(x)w/2|\le2\eta g_0w$, hence $D$ has the sign of $f'(x)$ and $|D|\ge g_0ab/4$ if $\eta\le1/8$.
  Only a crossing *in $G$* makes this work, which is why §2 is needed.
* **Both signs.** For $f'>0$ go right of the last upward zero, where $0<z<2D$. For $f'<0$ go left of the first, where $2D<z<0$. In each case an intervening jump would force another upward zero on that side. The gain is at least $w|z||D|/(ab)\ge\kappa g_0w/(4n^2)$, and $w\ge\beta/(6nf_0)$ gives $n^{-3}$.
* **Height.** $H_0>6f_0$ gives $nL_{\rm bin}/f_0\ge nwH_0\cdot H_0/(4f_0)\ge3$, since the bin holds two observations.
* **Conditioning.** Only the block event is Poissonized, with failure $o(n^{-1/2})$. The consistency event is shown for the sample itself.

### §4

* Bounded variation: interior variations of disjoint intervals add to at most the total. $V_J/|J|\to|f'|$ almost everywhere, the singular part drops out. (5) needs only a derivative at $x$, jumps elsewhere are allowed. The comparator has bias at most $h\operatorname{TV}(f)^2$.
* The criterion "order $n^{2/3}$ exactly when $f'\ne0$ on a set of positive measure" follows on a compact interval. The Cantor example is right.
* Whole line: with $X=n|S|\max(\sup f,V)$, (1) gives $C(\sqrt X+X^{2/3})$ for $X\ge1$. The deduction $m^-/n^{2/3}\to\infty$ in probability when $I=\infty$ is right.

## Numerical checks

| Check | Result |
|---|---|
| (3), exact Poisson masses, $a^2/\varepsilon^2=1$ to $4096$ | $a\sup S_a\le1.60$, $a^2\operatorname{Lip}\le1.03$ |
| $e^{y-y^2}\le1+y$ on $\lvert y\rvert\le1/2$ | Holds, equality only at $0$ |
| Split identity, and $\lvert D\rvert\ge g_0ab/4$ under (5) with $\eta=0.12$, random and one-sided worst errors, 3000 bins | Identity error $4\cdot10^{-14}$, smallest $\lvert D\rvert/(g_0ab)=0.33$ |
| Estimate (2), below | Small for small $\lvert D\rvert$, however $D$ is spread |

For (2) I computed the dual bound $\min_\lambda\{\lambda+\sup_u[\varepsilon\#_D(u)-\lambda e(u)]\}\ge B_\varepsilon(D)$ by dynamic programming. The heights of $u$ lie on a grid of step $\varepsilon/4$. $D$ consists of equally spaced intervals of total length $\delta$.
Means over only 2 paths, so quite noisy. For $\delta=1$ the value is about $6.9$.

| Intervals in $D$ | $\delta=1/64$: $\varepsilon=.0032$ | $.0016$ | $\delta=1/512$: $\varepsilon=.0032$ | $.0016$ |
|---:|---:|---:|---:|---:|
| 1 | 0.77 | 0.66 | 0.35 | 0.37 |
| 4 | 0.95 | 0.83 | 0.27 | 0.31 |
| 16 | 1.10 | 1.00 | 0.29 | 0.28 |
| 64 | 0.88 | 0.96 | 0.22 | 0.25 |
| 256 | 0.73 | 0.89 | 0.15 | 0.19 |

At $\varepsilon=.0008$ the values for 1 to 16 intervals are 0.97 to 1.05 and 0.19 to 0.38 (the run was stopped there). Scattering $D$ does not help the curve. This was the most likely way for (2) to fail.

## The lower bound needs no global hypothesis

*My remark, unrefereed.* §3 uses $H^1$ or bounded variation only to get $L_*=o_P(1)$, and only to exclude bins longer than $h_0/2$ near $G$. Step 1 of section 4 of general-densities.md does this locally:

* Suppose such a bin $[l,r)$ comes within $\nu\ll h_0$ of $x\in G$ and extends at least $h_0/5$ to its right (otherwise reflect). Let $q=x+h_0/10$, and $p=l$ if $l\ge x-h_0/20$, otherwise $p=x$. Cut $K=[p,q]$ into $k$ equal bins.
* By (5) the loss on $K$ falls by at least $cg_0^2h_0^3$, for small $\eta$ and a large fixed $k$. Each remaining part $B'$ has length at least $h_0/20$ and gains at most $(P_n-P)(B')^2/|B'|$. All noise is $O_P(1/n)$ by Dvoretzky–Kiefer–Wolfowitz.
* So the probability that a fit within $cg_0^2h_0^3/2$ of the infimum has such a bin tends to zero. Nothing about $f$ outside the $h_0$-neighbourhood of $x$ was used, not even $f\in L^2$.

All other steps of §3 are local: replacement between two buffer knots, guards in the coordinate $t$, splits inside one bin. This gives

> **For every density $f$ on $\mathbb R$**, let $E$ be the set where $f$ (some version) has an ordinary derivative, and $I_E=\int_E(f|f'|)^{1/3}$. Then for every $M<\infty$
> $$\Pr\{m^-\ge c_*\min(I_E,M)\,n^{2/3}\}\to1,$$
> also simultaneously for all fits within $c_{f,M}n^{-3}$ of the infimum.

Under condition (T) of [theorems.md](../notes/theorems.md) $f$ has bounded variation inside each $S_k$, so $E$ has full measure and $I_E=I(f)<\infty$. So the lower bound in Theorem A would hold under (T) alone, and the words "bounded interval" in that row could go.

## Taken on trust

* The tube lemma with all fixed moments, the crossing lemma, the leaf charge, the $O(1)$ and $O(\sqrt n)$ conditioning costs, and the probability of the buffer, return and guard event. I checked that they are quoted correctly and used in their range. In Lean the final theorem is for the linear density only. The two Poisson lemmas there do not involve a density.
* The birthday law for the uniform density.
* The tail examples and Proposition 4 cited in §4.

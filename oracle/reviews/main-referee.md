# Referee report on the main theorems and on the risk side of attainment

Scope: [theorems.md](../notes/theorems.md), section "Main theorems: $H^1$", and the first bullet of "Attainment".
[note/histograms.tex](../note/histograms.tex), Theorems "oracles" and "feasible", with [sharp-honest-oracle.md](../notes/sharp-honest-oracle.md), [honest-oracle.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/honest-oracle.md), [note-pilot.md](../notes/note-pilot.md) and [whole-line-pilot.md](../notes/whole-line-pilot.md).

## 1. Verdicts

No fatal error. One statement is false as written (issue 1). It concerns a remark, not Theorem 1 or 2.

| Result | Verdict |
|---|---|
| Theorem 1, $H^1[0,1]$ | Correct, given Theorems A and B |
| Theorem 1, $H^1(\mathbb R)$, monotone tails, some moment | Correct, given Theorems A and B |
| Theorem 2, $I(f)\in(0,\infty]$ and $\liminf m^-/n^{2/3}\ge\kappa I(f)$ a.s. | Correct for every $f\in H^1(\mathbb R)$. The quoted proof needs one changed sentence when $I(f)=\infty$ (issue 3) |
| Theorem 2, $\mathbb E\,m^+=o(n)$ and its sharpness | Correct. A stronger form holds (issue 5) |
| Table, rows 1 to 5 | Correct |
| Table, last row | Correct. A second, elementary proof is in section 3 |
| Every $\beta\in(\frac23,1)$ occurs, for $m^-$ and $m^+$ | Correct, as an order in mean |
| Remark "when exactly", $\lvert xf'\rvert\ge cf$ | Correct |
| Remark on jumps | **Gap.** False for partitions of the line, correct for partitions of the given interval (issue 1). "Nothing lies in between" is false for $m^+$ (issue 2) |
| Theorem "oracles", $n^{2/3}S_n\to C\int(f\lvert f'\rvert)^{2/3}$ and $n^{2/3}D_n\to K\int(f\lvert f'\rvert)^{2/3}$ | Correct for every density in $H^1(\mathbb R)$, with and without the grid |
| Theorem "feasible", any pilot with $\mathbb E\lVert g-f\rVert^2=o(n^{-2/3})$ | Correct. $g$ need not be a density |
| Gaussian pilot on $\mathbb R$, $s>1$, $b=n^{-1/3}\log(en)$ | Correct |
| Reflected pilot on $[0,1]$, $1<s<\frac32$ and beyond, bandwidth with sample standard deviation | Correct |
| Attainment bullet in theorems.md | True on $\mathbb R$, false on $[0,1]$ without reflection (issue 4) |

## 2. Issues

### Part 1

**1. Remark on jumps, and section D. Severity: gap (false as stated).**
theorems.md defines $H$ on partitions of $\mathbb R$, as [general-densities.md](../notes/general-densities.md) does. The bound $m^-\le2k-1$ "for every sample and every $n$" is proved in [step-counts.md](../notes/step-counts.md) and in Lean for partitions of $[0,1]$, which have knots at 0 and 1. On the line it fails.

*Reason.* A bin with empirical mass $\hat p$, probability $p$ and length $w$ contributes $\hat p(\hat p-2p)/w$ to $\int H^2-2\int Hf$. If $\hat p>2p$, an end bin gains by extending beyond the support, and its cost tends to 0. So observations near an end point can be discarded at no cost, in an extra bin.

*Counterexample, $k=2$.* $f=1.58$ on $[0,\frac12)$, $0.42$ on $[\frac12,1]$, $n=12$, sample
0.0364, 0.0858, 0.2518, 0.2670, 0.3345, 0.4261, 0.5272, 0.5962, 0.7278, 0.8003, 0.8958, 0.9995.

| Occupied bins | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Partitions of $[0,1]$ | $-1.0001$ | $-1.1270$ | $-1.1428$ | $-1.1428$ | $-1.1428$ |
| Partitions of $\mathbb R$ | $-1.0001$ | $-1.1281$ | $-1.1728$ | $\mathbf{-1.1930}$ | $-1.1930$ |

Entries are the infimum of $L-\int f^2$ with that number of bins, by dynamic programming over observations (both sides), the jump and a grid of 400 cells. For the unrounded sample, grids of 40, 400 and 1600 cells agree to six digits in the bold column and the one before.
The four bins have knots at 0, just right of 0.4261, just right of 0.5962, at 0.9995 and at $R\to\infty$. By hand the first three contribute $-0.9933$, $-0.1447$ and $-0.0550$, the last $0$. So $m^-=4>3=2k-1$.
The margin is strict, so this happens with positive probability. For iid samples from this $f$ the share with $m^->3$ was about 5% at $n=12$ and $25$, and 2% at $n=50$ and $100$.

*Repair,* either of:

* Say "with partitions of the given interval" in the remark and in section D. This is what is proved and formalized.
* On the line, use $m^-\le2k+1$ for every sample. Proof: merging two neighbouring bins inside one flat piece never raises the loss. Do this in any near-minimizer. At most $k$ occupied bins then lie inside a piece, and at most $k+1$ others contain a jump or an end point.

For $k=1$ the value $m^-=1$ holds in both conventions, since one bin has loss zero. So Theorem 1 is not affected. Theorems A and B do not see a bounded number of bins either.
(Heuristic: discarding pays only if the outer observation is within about $n^{-3/2}$ of the end, so $2k-1$ should hold on the line with probability tending to one.)

**2. "Nothing lies in between." Minor.** For $m^-$ this is right: bounded or $n^{2/3}$. For $m^+$ it is not, since step densities have $m^+$ of order $\sqrt n$ (section D).
*Repair:* "In the first case $m^+$ has order $\sqrt n$. So $m^-$ is either bounded or of order $n^{2/3}$."

**3. Theorem 2, the quoted local proof when $I(f)=\infty$. Minor.** [limit-theorem.md](../notes/limit-theorem.md), section 2, chooses $G$ "with $I_{\mathbb R\setminus G}(f)$ as small as we like", using $I(f)<\infty$ from (T). The end of section 6 repeats this. Neither makes sense for $I(f)=\infty$ or without (T).
*Repair,* to be written in the proof:

* Fix $R\in\mathbb N$ and take $[-R,R]$ as the only piece. $f$ is bounded and of bounded variation there.
* Choose compact $G_j\subset(-R,R)$ with (2.1) and $I_{G_j}(f)\uparrow I_{[-R,R]}(f)$. This is finite: $I_{[-R,R]}\le(2R)^{1/3}(\int f)^{1/3}(\int_{-R}^R|f'|)^{1/3}$ by Hölder.
* Sections 2 to 4 and the lower half of section 6 give $\liminf m^-/n^{2/3}\ge\kappa I_{G_j}(f)$ almost surely, for all $j,R$ at once. Let $j\to\infty$, then $R\to\infty$.

I checked each step for a hidden use of the tails. There is none:

| Step | What it needs |
|---|---|
| Lemma 1 | $\sup\lvert P_n-F\rvert$ and $f$ near $G$. Bins may be arbitrarily long |
| Lemma 2 | $f$ bounded, of bounded variation and $\ge f_0/2$ near $G$. Locality between two knots |
| Lemmas 3, 4 | Increments of the sample near $G$ |
| Proposition 5 | (2.1) at points of $G$ |
| Lower bound, section 6 | One point of $G$ in the bin, and $\sum_{\rm bins}nL\le\Lambda T$ near $G$ for the high bins |
| Lemma 7 | Not used. Its conditions on $\tau_n$ can be dropped |

Zeros are harmless because $G\subset\{f\ge f_0\}$. Oscillating tails are harmless because nothing outside $[-R,R]$ enters. $L_*$ is finite since $f\in L^2$.

**4. Attainment bullet: the domain is missing. Minor in the sources, a gap in theorems.md.** "For $f\in H^s$, $s>1$, a Gaussian kernel estimate with bandwidth $n^{-1/3}\log(en)$ does this" is proved on $\mathbb R$. The section also covers $H^1[0,1]$.
There, if $f$ does not vanish at an end point, the plain estimate has squared bias at least $cb$, that is order $n^{-1/3}\log n\gg n^{-2/3}$.
*Repair:* "on $\mathbb R$. On $[0,1]$ reflect the estimate at both ends."

**5. Sharpness of $o(n)$. Not an error, a stronger statement is available.** "$\mathbb E\,m^-/r_n$ unbounded" can be replaced by "$\mathbb E\,m^-/r_n\to\infty$". This is remark A of [heavy-tail-referee.md](heavy-tail-referee.md), marked there as unread. I checked it and it is correct:
take $n_k\ge4^k$ with $r_n\le4^{-k}n$ for all $n\ge n_k$, and $L_k=n_{k+1}^2$. For $n_k\le n<n_{k+1}$ use $x\ge\exp(n^{3/2})$. Then $n\{F(3x)-F(x)\}\le Cn^{-1/2}$, component $k$ has mass at least $c2^{-k}$ there, and $n2^{-k}\ge\sqrt n$. So $m^-\ge cn2^{-k}\ge c2^kr_n$ with probability tending to one.
Say also that $r_n>0$.

**6. "Uniformly over the minimizers." Minor.** The infimum need not be attained, since bins are $[a,b)$ and since end bins can be infinitely long in the limit. The refereed statement is about fits with loss below $L_*+\tau$, $\tau\downarrow0$ at fixed sample.
*Repair:* "uniformly over fits whose loss tends to the infimum at fixed sample", and $m(H)$ in the denominator.

**7. Wording of the table and its consequence. Minor.**

* Theorem 1 gives almost sure convergence, the table is about $\mathbb E\,m^\pm$. Row 1 needs the $L^1$ part of Theorem A. *Repair:* add "and in every $L^p$" to the first limit of Theorem 1.
* Row 5 is row 6 with $k=2$. *Repair:* drop row 5, or say $k\ge3$.
* "Every exponent occurs" should read "every exponent in $[\frac23,1)$", and "gives exactly $n^\beta$" should read "gives order $n^\beta$, for $\mathbb E\,m^-$ and $\mathbb E\,m^+$". The exponent 1 is approached by $n/\log n$, but $n$ itself is impossible.
* Say how the tails are joined: $x$ replaced by $s=\sqrt{A^2+x^2}$ with $A$ so large that all iterated logarithms are at least 1, then normalized. Then $1/(sL(\log s))$ is smooth, strictly decreasing in $|x|$ and bounded, with $f'=O(f/|x|)$. So it lies in $H^1(\mathbb R)$, for every row.
* "Up to $O(n^{2/3})$" in the proof should be "up to constant factors and $O(n^{2/3})$". For $m^-$ mention that this uses strict monotonicity (last sentence of Theorem 1 in tail-criterion.md).

### Part 2

**8. Slow convergence on the grid. Minor, for the paper.** The grid has $4n^{1/12}$ cells per unit $h=n^{-1/3}$. That is 10 cells at $n=65536$ and 13 at $n=10^6$. The limit is right, but the finite-$n$ grid oracle is well above it. For $n=10^6$ on $[0,1]$, ratio of $n^{2/3}\,\mathbb E L$ to $\int(f|f'|)^{2/3}$ (200 samples, standard error at most 0.004):

| Cells per $h$ | 10 | 20 | 40 | 80 | 160 |
|---|---:|---:|---:|---:|---:|
| $f=\frac12+x$ | 0.292 | 0.266 | 0.252 | 0.236 | 0.233 |
| $f\propto1+3\lvert x-0.4\rvert^{0.6}$, $f'$ unbounded | 0.316 | 0.281 | 0.264 | 0.244 | 0.233 |

Both rows fall towards the simulated $C\approx0.219$. *Repair:* one sentence that the grid costs about a third at such sizes, or a finer grid.

**9. Data-driven bandwidth on the line. Not an error, an easy extension.** The theorem fixes $b=n^{-1/3}\log(en)$, which has no scale. The study uses Sheather–Jones and says honestly that the condition is unverified. No property of the selector is needed if it is clipped:

> Let $b_*=n^{-1/3}\log(en)$, $f\in H^r(\mathbb R)$, $1<r\le2$, and let $\hat b$ be **any** measurable function of the sample with values in $[b_*/w_n,w_nb_*]$, $w_n\ge1$, $w_n(1+\log w_n)^2=o(\log n)$. Then $\mathbb E\|g_{\hat b}-f\|^2=o(n^{-2/3})$.

*Proof.* Let $Y_b=g_b-K_b*f$. Then $\sup_b\|Y_b\|\le\|Y_{b_*}\|+\int\|\partial_{\log b}Y_b\|\,d\log b$ over the range. $\partial_{\log b}K_b$ has squared $L^2$ norm $C/b$, so $\mathbb E\|\partial_{\log b}Y_b\|^2\le C/(nb)$.
By Minkowski $\mathbb E\sup_b\|Y_b\|^2\le C(1+\log w_n)^2w_n/(nb_*)=o(n^{-2/3})$. The squared bias is at most $C(w_nb_*)^{2r}=o(n^{-2/3})$. $\square$

For example $\hat b=\hat\sigma b_*$ with any scale estimate clipped to $[1/w_n,w_n]$, $w_n=1+\log\log(3n)$. No moment, and no rate for $\hat\sigma$, is needed. The same proof works for the reflected estimate.

**10. The case $s=1$. Not an error, worth a remark.** For each fixed $f\in H^1(\mathbb R)$ some deterministic bandwidth sequence works. By dominated convergence the squared bias is
$$
b^2\int\xi^2|\hat f|^2\,\frac{(1-e^{-b^2\xi^2/2})^2}{b^2\xi^2}\,d\xi=o(b^2),
$$
so take $b=n^{-1/3}\omega_n$ with $\omega_n\to\infty$ slowly enough for this $f$. The condition $s>1$ is needed only for one bandwidth that serves all $f$. Whether one data-driven rule attains the constant on all of $H^1$ is not treated in these notes.

**11. Pilots. Minor wording.** theorems.md says "pilot density". Neither non-negativity nor mass one is used. $g$ must be jointly measurable, with $\mathbb E\|g-f\|^2<\infty$. For partitions without a grid a minimizer $H_g$ need not exist.
*Repair:* minimize over the finite grid family, as the paper does, or replace $L(H_g)$ by its limit along near-minimizers. The same inequality holds.

**12. Which grids. Minor.** The proof uses only: core $[-M,M]$ with $M\to\infty$, mesh $o(n^{-1/3})$, exterior widths between $ch$ and $Ch$. Unit knots cost a bounded number of forced cuts on each $[-A,A]$, which is $o(n^{1/3})$ blocks. This also explains why the constants in the two versions ($2n^{1/12},4n^{5/12}$ against $n^{1/12},n^{5/12}$) do not matter. Say so once.
In theorems.md "$n^{1/3}$ cells" should be "cells per unit length", or refer to $[0,1]$.

**13. Outdated sentence in histograms.tex, "Scaling". Minor.** "Whether these ratios stabilize remains open" (count over $n^{1/3}$ on the grid). For $f=\frac12+x$, [tolerance.md](../notes/tolerance.md) gives order $n^{4/15}G^{1/5}$ on $G$ cells. With $G\asymp n^{5/12}$ this is $n^{7/20}$, so the ratio grows like $n^{1/60}$.
The normal density on the paper's grid is not covered by that note, but the sentence should mention it.

**14. sharp-honest-oracle.md, section 5. Typo.** "$D(1)>0$ almost surely" should be "$D(1)>0$, since the free infimum is positive almost surely".

## 3. What I rederived

### Part 1

* **(T) in Theorem 1.** $f\ge0$ is integrable and monotone for $|x|\ge r$, so it decreases outwards. On $S_j=[2^jr,2^{j+1}r]$ the variation is at most the supremum $f(2^jr)$, so $w_j=2^jrf(2^jr)$. As $P(S_{j-1})\ge2^{j-1}rf(2^jr)$, $w_j\le2P(S_{j-1})\le C2^{-\delta j}$. The middle is one piece, since $H^1$ functions have bounded variation on bounded intervals.
  This needs $r>0$, which costs nothing.
* **$0<I(f)<\infty$.** $f'=0$ a.e. forces a constant. Where $f=0$ and $f'$ exists, $f'=0$, because this is a minimum. Finiteness is Hölder on each piece and $\sum w_j^{2/3}<\infty$.
* **Remark, slope condition.** $\int_r^{2r}f^{2/3}x^{-1/3}dx\ge2^{-1/3}(rf(2r))^{2/3}$, so $\sum_jw_j^{2/3}\le C(1+I(f))$. An almost everywhere slope bound is enough, and tails that reach zero are allowed. If $I(f)=\infty$, Theorem 2 gives $m^+\ge m^-\gg n^{2/3}$ almost surely.
* **Jumps.** Absolute continuity on closed pieces gives bounded variation, hence (T) with one piece. If $f'\ne0$ on a set of positive measure, $0<I(f)<\infty$ and Theorem A applies. Zero pieces and equal neighbouring heights are harmless.
* **Rows 2 to 5.** Orders and sums as in heavy-tail-counts.md. Its section 2 gives $\Pr(m^-\ge ca_n)\to1$, hence the lower bound for $\mathbb E\,m^-$ too. With $p=1/\beta\in(1,\frac32)$ this gives order $n^\beta$.
* **Last row, as written.** With $y=\log x$, $f=1/(xL(y))$, $h_n\asymp x(nxf)^{-1/3}$ if $nxf\ge1$ and $h_n\le C/(nf)$ otherwise. So $\Psi_n$ is of order
  $\int\min\{n/L,(n/L)^{2/3}\}dy$ up to $O(n^{2/3})$. The terms meet at $L(Y)=n$, i.e. $Y=n/L_0(Y)$. Since $L_0$ varies slowly, $\int^Y(n/L)^{2/3}dy\sim3Y$. Beyond $Y$ the integral is $n/\log_{k-1}Y$, because $\bigl(1/\log_{k-1}y\bigr)'=-1/L(y)$.
  $L_0\ge(\log_{k-1}y)^2$ gives $Y=o(n/\log_{k-1}n)$, and $\log_{k-1}Y\sim\log_{k-1}n$. Numerically the ratio of the integral to $n/\log_{k-1}n$ at $n=10^{35}$ is 1.17, 1.03 and 1.02 for $k=2,3,4$, and decreases to 1.
* **Last row, second proof without tail-criterion.md.** Use heavy-tail-counts.md only.
  *Lower:* $x\ge e^n$. There $n\{F(3x)-F(x)\}\le Cn/L(n)\to0$ and $n\Pr(\log X>n)\asymp n/\log_{k-1}n$. This is at least $\sqrt n$, so section 2 there applies.
  *Upper:* shells $j\le\sqrt n$ give at most $Cn^{5/6}$ by Hölder. Beyond them there are $O(n/\log_{k-1}\sqrt n)=O(n/\log_{k-1}n)$ observations. This is row 5 of that note word for word, and I recommend quoting it instead.

### Part 2

* **Loss identity, scaling.** With $h=n^{-1/3}$, a block of length $hT_n$ and $\rho=T_n/T$, $n$ times the loss is $\rho B_{g_n}(I)+(\Delta_IU_n)^2/(\rho|I|)$. Exact.
* **Lebesgue points.** At a common Lebesgue point of $f'$ and $|f'|^2$ the block average of $|f'-f'(x)|^2$ tends to 0, since it equals $\overline{|f'|^2}-2f'(x)\overline{f'}+f'(x)^2$. So $g_n\to f'(x)t$ in $H^1[0,T]$. The blocks only have to contain $x$, so snapping and dependence on $n$ do no harm. No continuity of $f'$ is used.
* **Brownian limit.** $\operatorname{Var}U_n(T)\to Tb$. Bridge plus independent linear part gives $\sqrt b\,W$. For $b=0$, $\mathbb E\sup|U_n|\le4\sqrt{p/h}\to0$.
* **Convergence of the infimum.** Merging pieces with combined length at most $\delta$ never raises the increment cost, also at free ends, and raises the bias by at most $\rho\delta^2\|g_n'\|^2$. After that the number of pieces is bounded, so compactness applies. This handles any number of microscopic bins. Testing with snapped partitions gives the other direction on the grid.
* **Uniform integrability.** At fixed $x$ from $\mathbb E(m-np)^4\le3(np)^2+np=O(n^{4/3})$. Over $x$ the one-piece bound is $C_T(\overline{|f'|^2}+\sup f)$, and the block averages converge in $L^1$. Correct.
* **Boundary cost $A-D=O(1)$.** The repair of an end gap of length $l$ costs at most $\sum_{j<\lfloor l\rfloor}U_j$ and gains $(l-2)_+^3/12$. The two old long pieces are different, the retained pieces were already charged, and the bound is uniform over random $l$. $D(1)>0$ as stated, so $0<C<K$. The saving $T^3/16$ against $\chi^2_1$ is right.
* **From blocks to the line.** Cutting gives a pathwise lower bound with the original probabilities and sample size. Outside $[-L,L]$ the upper bound uses deterministic bins with scaled risk at most $\int_{|x|>L}(4|f'|^2+2f)$. **No moment is used.** $\int(f|f'|)^{2/3}\le\|f'\|_2^{2/3}$.
* **Order of limits.** $n\to\infty$ at fixed $T\in\mathbb N$ and $L$, for almost every $x$. Then $T\to\infty$, dominated by $2(a^2/12+b)$. Then $L\to\infty$. Correct.
* **Measurability.** The infimum over a countable family: rational knots from the left keep the membership of a fixed sample, and only occupied bins matter. On the grid the family is finite and the smallest index is a measurable choice.
* **Pilot inequality.** $\|\hat H-f\|\le\|\hat H-g\|+\|g-f\|\le\|H^*-g\|+\|g-f\|\le\|H^*-f\|+2\|g-f\|$, for any $g\in L^2$, whatever its dependence on the sample. Then Minkowski in $L^2(\Pr)$. Only the error on the core matters, since both fits agree outside.
* **Gaussian pilot on $\mathbb R$.** Variance $\le\|K\|^2/(nb)$, squared bias $\le Cb^{2r}\|f\|_{H^r}^2$, $r=\min(s,2)$. With $b=n^{-1/3}\log(en)$ they are $n^{-2/3}/\log(en)$ and $n^{-2r/3}\log^{2r}(en)$, both $o(n^{-2/3})$ exactly for $r>1$.
* **Reflection, $1<s<\frac32$.** The derivative of the reflected $f$ is the odd extension of $f'\in H^{s-1}(0,1)$. For $\alpha=r-1<\beta<\min(s-1,\frac12)$ the crossing part of the seminorm is at most $C\int|f'|^2x^{-2\alpha}dx$, finite by $f'\in L^{2/(1-2\beta)}$ and $x^{-2\alpha}\in L^{1/(2\beta)}$. So $r>1$ is available for every $s>1$. For $s\ge\frac32$ any $r<\frac32$ is enough. Both ends are treated alike.
* **Sample standard deviation in the pilot on $[0,1]$.** $\|\partial_{\log b}g_b\|=O(b_0^{-1/2})$ uniformly over samples and $\mathbb E(\log b/b_0)^2=O(1/n)$ on $[b_0/2,2b_0]$. Outside, the probability is exponentially small and $\|g\|^2\le G$. Correct, with room to spare. The argument of issue 9 needs no rate at all.
* **Compact lower and upper bounds in honest-oracle.md.** Fourth moment, Paley–Zygmund ($\frac1{16}$), edge strips ($\frac1{32}$) and the two cases are right.
* **Truncated weights in whole-line-pilot.md.** The missing kernel mass, rounding and cell averages cost $e^{-c/b^2}$ and $O(\Delta\|f'\|)$ in norm. Correct.

## 4. On trust

* Theorems A and B of limit-theorem.md and their inputs Q1 to Q9. I reread the lower half for its use of the tails, not the Brownian ground state or the tube lemmas.
* Theorem 1 of tail-criterion.md, used by the first proof of the last row only. The second proof avoids it but uses the shell bound of heavy-tail-counts.md, section 3, which rests on the tube lemma.
* Section 4 of heavy-tail-counts.md for $p=\frac32$. Proposition 4 of general-densities.md for the sentence on staircases.
* The value $C\approx0.219$ is a simulation. My computation is consistent with it but not a second estimate.
* The Lean files were not built. The remark on regular histograms, the tables of the study and the Cauchy count in histograms.tex were not refereed. I did check the lower count bound $cn^{1/3}$ there, and it is correct.

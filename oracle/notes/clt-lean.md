# The variance and the normal limit of the bin count on an interval

**Status.** All theorems and numbered lemmas are proved in Lean, in `oracle/lean/CountClt`, with the standard axioms. This note has the statements and the idea of each proof. Referee reports by AI agents: [on sections 3 to 9](../reviews/clt-lean-referee.md), [on section 10](../reviews/window-near-referee.md), [on section 11](../reviews/clt-class-referee.md). They cite the longer first versions. No human has read this.

These theorems are about positive densities on $[0,1]$. The normal limit for densities with finitely many pieces on any interval, with tails, zeros and poles, is in [normal-limit.md](normal-limit.md). It uses the lemmas below.

## 1. The theorems

$m$ is the least or the greatest number of occupied bins among histograms with a loss arbitrarily close to the least one, for $n$ independent observations. Each of the first three classes contains the one before it.

| Density $f>0$ on $[0,1]$ | Result | In Lean |
|---|---|---|
| *Sloped*: $f$ or $-f$ has all difference quotients in $[1/\Lambda,\Lambda]$ | $cn\le\operatorname{Var}m\le Cn$ for large $n$, and $(m-\mathbb Em)/\operatorname{sd}(m)\Rightarrow N(0,1)$ | `count_normal`, `count_normal_cdf` in [Normal](../lean/CountClt/Normal.lean) |
| *Kinked*: Lipschitz, and every interval has a part of a fixed fraction of its length on which $f$ or $-f$ has slopes in $[1/\Lambda,\Lambda]$. For example a tent | the same | `count_normal_kinked` in [PiecesNormal](../lean/CountClt/PiecesNormal.lean) |
| *Bumpy*: Lipschitz, kinked away from finitely many points, and at each of these $\lvert f'\rvert$ has the size $\lvert x-x_0\rvert^\alpha$ for some $\alpha>0$. For example $f$ twice differentiable with $f''\ne0$ where $f'=0$ | the same | `count_normal_bumpy`, `bumpy_of_deriv` in [PiecesApprox](../lean/CountClt/PiecesApprox.lean), [PiecesCrit](../lean/CountClt/PiecesCrit.lean) |
| $C^1$ with $f'\ne0$ on each of finitely many closed pieces | $\operatorname{Var}m/n\to v$ and $(m-\mathbb Em)/\sqrt{vn}\Rightarrow N(0,1)$, with one $v>0$ for all these $f$ and for both counts | `count_clt`, `count_clt_pieces`, `count_clt_normal` in [LimitFinal](../lean/CountClt/LimitFinal.lean) |
| Twice differentiable with $f''\ne0$ where $f'=0$, or analytic and not uniform | the same, with the same $v$ | `count_clt_peak`, `count_clt_smooth` in [PeakLimit](../lean/CountClt/PeakLimit.lean), `count_clt_analytic` in [AnalyticLimit](../lean/CountClt/AnalyticLimit.lean) |

If $f'$ jumps between $\pm1$ on small sets, $f$ is nearly constant in a window, the best bins are long there, and the argument below does not apply.

## 2. The route in short

1. **Poisson sample size.** Then disjoint regions are independent.
2. **An exact cut.** Errors that do not vanish would add up over $n^{1/3}$ blocks. So all best partitions must share a knot exactly (sections 3 to 5).
3. **Efron–Stein over blocks** gives $\operatorname{Var}m\le Cn$ and shows that $m$ is close to the sum of the counts of separate windows (section 6).
4. **A wave in the density** gives $\operatorname{Var}(m-\beta N)\ge cn$ for every real $\beta$, where $N$ is the sample size (section 7).
5. **Fourier inversion in the sample size** gives the normal limit for fixed $n$ (section 8).

**Routes that fail.**

* *Fixed $n$ and a martingale over blocks.* Revealing one block changes the counts of all later blocks by $O(1)$ points each. The effect on far best partitions is not controlled.
* *The penalized value in place of the count.* $(V_\lambda-V_0)/\lambda$ depends little on each block, but its distance to $m$ has no variance bound of order $o(n)$.
* *Efron–Stein for single observations.* It gives $n^{4/3}$.

**Notation.** $W(x)=N[0,x)-nF(x)$. In global units length is $n^{-1/3}$ and height is $n^{1/3}$. The cost of a bin is
$$\frac{(W(r)-W(l))^2}{n(r-l)}+n\int_l^r(f-\bar f)^2 .\tag{2.1}$$
For the forced knot the units are $1/T$ for length, $T/\Lambda$ for height and $1/\Lambda^2$ for cost, $T=n^{1/3}$. In them a bin of length $h$ costs $\frac{(\Delta W)^2}h+\int(\varphi-\bar\varphi)^2$ exactly, where $\varphi$ or $-\varphi$ has slopes in $[1,\Lambda^2]$. $\hfill(2.2)$

$m_{ab}$ is the count for the data in $[a,b)$, with knots at $a$ and $b$. A point $\tau$ is a *cut* in a block if for all $a$, $b$ outside the block the counts for $[a,b)$ are the sums of those for $[a,\tau)$ and $[\tau,b)$.

## 3. The forced knot

**Lemma 1** (`forced_knot`, `forced_knot_anti`). Suppose that the path, seen from an observation at $0$, rises steeply on both sides to a height $M$, falls back before distance $1+\rho$, and then follows $-|t|/4$ closely up to distance $R$. If $\varphi$ has slopes in $[1,\Lambda']$ or in $[-\Lambda',-1]$, then every cheapest chain from a knot in $[-R,-2]$ to one in $[2,R]$ has a knot at $0$, with the left count. The constants do not depend on $R$.

*Idea.* The observation at $0$ is a deep hole next to high walls. A bin that passes over it pays more in noise than a knot there costs.

## 4. The probability of a cut

### 4.1 The ballot lemma

**Lemma 2** (`ballot_low`, `ballot_high`). Let $x_1,\dots,x_k$ be uniform on $[0,1)$, $N(u)=\#\{i:x_i<u\}$. Then $\Pr(N(u)\le\kappa u\ \forall u)\ge1-\frac k\kappa$ and $\Pr(1+N(u+)\ge\kappa u\ \forall u)\ge1-\frac\kappa{k+1}$. This stays true, with a factor, on the event that all count errors are small.

*Idea.* Put the points on a circle and rotate. For *every* configuration the set of good starting points has at least this measure. In the second case, at least $k+1-\kappa$ of $k+1$ points are good starting points.

### 4.2 The shape

**Lemma 3** (`shape_prob`). A block of length of order $n^{-1/3}$ has, with probability bounded below, an observation in its middle half from which the path has the shape of Lemma 1, within a narrow band around one fixed Lipschitz curve. The event depends on the counts in the block only.

*Idea.* At most one observation has the property, so the probability is an expected number, $n\int\Pr(\mathcal E(x))\,F(dx)$. Each side has probability at least $c/T$ (**Lemma 3a**, `right_band`, `left_band`): near $x$, given the number of points, the cone condition is the ballot event with another $\kappa$. So no change of measure is needed. Farther away a path follows any Lipschitz curve closely with positive probability.

### 4.3 From the shape to a cut

**Lemma 4** (`block_cut`). If a block has the shape and the path outside the block stays in a cone from the ends of the block (the *guard*), the observation is a cut.

*Idea.* On the event the path has linear growth from every point of the block. So a bin that covers much more than unit length on both sides of a point can be split there with a gain. Hence there are knots on both sides of the observation, and Lemma 1 applies between them.

## 5. Runs without a cut

**Lemma 5** (`run_prob`, `run_prob_two`). A row of $k$ blocks has no cut with probability at most $Ce^{-c\sqrt k}$. The same holds for a common cut of two samples that agree in the row and have different laws outside it.

**Window lemma** (`poisson_window`). The number of up-crossings of the count over any curve of energy $E$ in a region with $r\beta$ expected observations is at most $\sqrt{r\beta}\,(K+30E)$, with one $K$ for all curves and all moments of $K$ bounded. $\hfill(5.1)$

**Lemma 6** (`envelope`, `envelope_row`). The count between two cuts in the blocks $i-k,\dots,i+k$ is at most $Y_{i,k}$ with $\|Y_{i,k}\|_p\le C_p(k+1)n^{1/3}$. *Idea.* The best partition costs no more than the partition at the block ends. This bounds its energy. Use (5.1).

## 6. Upper bounds

### 6.1 The product space

**Lemmas 7 and 8** (`glue_law`, `efron_stein_blocks`). The Poisson sample is the union of independent samples in the blocks, and $\operatorname{Var}T\le\frac12\sum_i\mathbb E(T-T^{(i)})^2$ where block $i$ is resampled.

### 6.2 The defect of a decomposition

**Proposition 8** (`defect_variance`). Cut $[z_0,z_K)$ into $K$ windows of length at least $bn^{-1/3}$, and let $T=m_{z_0z_K}-\sum_am_{z_az_{a+1}}$. In the Poisson model $\operatorname{Var}T\le CKn^{2/3}$ and $\operatorname{Var}m_{z_0z_K}\le C(z_K-z_0)n+Cn^{2/3}$.

*Idea.* Resample block $i$. Between the nearest common cuts on its two sides everything changes, outside nothing. If both cuts lie in the same window as the block, the count of the whole and the count of the window change by the same number, so $T$ does not change. So only blocks near the ends of the windows count, and their contributions decay like $e^{-c\sqrt h}$ with the distance $h$ to the end.

For one inner point also $\mathbb ET^4\le Cn^{4/3}$ (`point_defect`).

### 6.3 Fixed sample size

**Lemma 9** (`iid_transfer`, `defect_transfer`). (a) If $Z\ge0$ depends on a region of probability at most $\frac12$, then $\mathbb E_nZ\le C\,\mathbb E_{\rm Poi}Z$. (b) $\mathbb E_nD^2\le(C\sqrt n\,\mathbb E_{\rm Poi}D^4)^{1/2}$ for any $D$. **Lemma 10** (`window_tv`) bounds the difference of the two means for a small region.

Cut $[0,1]$ at the median. Each half has probability $\frac12$, so (a) applies to it. The defect at the median is $o(\sqrt n)$ by (b). This gives $\operatorname{Var}_nm\le Cn$ (`variance_upper`).

## 7. Lower bound

**Proposition 13** (`variance_lower`). In the Poisson model $\operatorname{Var}(m-\beta N)\ge cn$ for large $n$ and all real $\beta$.

*Idea.* Cut $[0,1]$ into $K\asymp n^{1/3}/L$ windows. In window $a$ multiply the density of the data by $1+h_a$, where $h_a=\pm S n^{-1/3}$ alternates so fast that the mean path becomes a triangular wave, and keep the target $f$. The likelihood ratio $1+\xi_a$ has $\mathbb E\xi_a^2\le e^{S^2L}$. The mean of $N$ does not change. By the inequality of Cauchy and Schwarz with $\sum_a\xi_a$,
$$\operatorname{Var}(m-\beta N)\ge\frac{\bigl(\sum_a(\mathbb E_am-\mathbb Em)\bigr)^2}{\sum_a\mathbb E\xi_a^2}.\tag{7.1}$$

* *Step 1* (`wave_outer`). By common cuts next to the window, only the count in the window changes, up to $Cn^{1/3}$ bins with $C$ independent of $L$.
* *Step 2* (`wave_few`). The wave lowers the count in the window to $(CS^{-1/2}L+C_S)n^{1/3}$: knots lie on the path, so on each half wave all knots lie close together, in a piece of length about $S^{-5/3}$.
* *Step 3* (`poisson_mean_lower`). Without the wave the windows have together at least $c_0n^{2/3}-CKn^{1/3}$ bins.

Choose $S$ large, then $L$ large. The sum in (7.1) is at most $-cn^{2/3}$.

The same proof works for a part $[u,v]$ of $[0,1]$ with any statistic of the data outside added to $m$ (`variance_lower_part_of`). Section 11 uses this.

## 8. The normal limit for fixed $n$

Cut $[0,1]$ into windows of equal probability and $L$ units of length. Let $Y_a$ be the centred counts of the windows, $S=\sum_aY_a$, $U_a$ the centred numbers of observations, and
$$V=\tfrac1n\sum\operatorname{Var}Y_a,\qquad\varrho=\tfrac1n\sum\operatorname{Cov}(Y_a,U_a),\qquad w=V-\varrho^2 .$$

**Lemma 14** (`window_clt`). For fixed $L$: $\mathbb E_ne^{itS/\sqrt n}-e^{-wt^2/2}\to0$, $\mathbb E_nS/\sqrt n\to0$ and $\mathbb E_nS^2/n-w\to0$.

*Idea.* $N$ is an integer, so with $\Phi_n(t,u)=\mathbb E_{\rm Poi}\exp\frac i{\sqrt n}(tS+u\sum U_a)$
$$\mathbb E_ne^{itS/\sqrt n}=\frac{\int_{-\pi\sqrt n}^{\pi\sqrt n}\Phi_n(t,u)\,du}{\int_{-\pi\sqrt n}^{\pi\sqrt n}\Phi_n(0,u)\,du}.\tag{8.2}$$
$\Phi_n$ is a product over independent windows and is close to a normal density. Completing the square in $u$ gives $w$.

**The theorem.** By Proposition 8 and Lemma 9, $m-S$ has a standard deviation of at most $\sqrt{C_f/L}\sqrt n$ up to a constant, for large $n$. By Proposition 13 with $\beta=\varrho$, $\sqrt w\ge\sqrt c-\sqrt{C_f/L}$. Let $n\to\infty$, then $L\to\infty$. No limit of $w$ is needed. In Lean the last step is `normal_limit`, for any statistic and any sequence of laws.

## 9. What a larger class needs

`count_normal_of` and `variance_upper_of` hold for every positive Lipschitz density (`Regular`) that has cuts with the tail of Lemma 5 (`HasCutter`) and the lower bound of section 7 (`VarianceLow`). The slope of $f$ enters through these two facts only.

## 10. The limit of the variance

Here $f\in C^1$, $f>0$, $f'\ne0$. The local unit of length is $\ell(x)=(f/(nf'^2))^{1/3}$, and $N_0=nf\ell$.

### 10.1 The statement

**Proposition 12** (`window_var_of`). For each $L$ there is $v_L$ such that for all $f$ and all windows $I_n$ of $L+o(1)$ units $\operatorname{Var}m_{I_n}/N_0\to v_L$ and $\operatorname{Cov}(m_{I_n},N(I_n))/N_0\to0$ in the Poisson model. $v_L$ does not depend on $f$, on the sign of $f'$ or on the choice of $m$.

### 10.2 Rigidity for a fixed length

**Lemma 11** (`rigid_window`). In the Gaussian model of [sharp-count-lean.md](sharp-count-lean.md), section 4, $\mathbb E[2V-V_\eta-V_{-\eta}]\le\vartheta\eta$ for fixed $L$, small $\eta$ and small mesh. *Idea.* As for long chains, but both chains start at the same point. So close slopes give close curves at once, and no pins are needed.

### 10.3 The count is close to a function of the mesh

**Lemma 12** (`window_near`, in probability). For small $a$, then small $\eta$, then large $k$, the count of the window divided by $\sqrt{N_0}$ is close to $A^+_\eta=(V_\eta-V_0)/\eta$, as a function of the standardized counts in $k$ equal cells of the window. The choice of $a,\eta,k$ serves all $f$.

*Idea*, for a nearly best partition $B$ of the window.

1. *Count and up-crossings* (`winFit_count`). The occupied bins are the up-crossings minus the contacts. Each contact allows a split with a gain, unless an observation follows at once.
2. *Up-crossings and tube mass* (`winFit_tube`). Lemma 6 of sharp-count-lean.md, for a window of fixed length.
3. *From $B$ to a mesh chain* (`winFit_cost`, `winFit_chain`). From a knot go to the first knot at distance at least $\rho$, and round down to the mesh. A step is then one bin of $B$, except within $\rho$ of its two ends. So its cost and its tube mass, for the cost $c+\eta'\Phi$, are at most those of $B$ up to a function of the end points, which adds up along the chain, and up to a small error.
4. *Tilt.* With $\eta'=\pm\eta$ the tube mass of $B$ lies between $A^+_\eta$ and $A^-_\eta$ up to (excess)$/\eta$. Use Lemma 11.

### 10.4 Proof of Proposition 12

Convergence in law of the cell counts gives the limit of the means of bounded functions of them. The bound for $A^+_\eta$ grows as $a\to0$, so closeness in probability gives closeness in $L^2$ only after cutting both variables at a height $M$ and using $\mathbb EX^4\le C$. Two sequences are close to the same function, so they have the same limit. For the covariance: adding a constant to all cell counts does not change $A^+_\eta$. So $A^+_\eta$ is even and the total is odd under a reflection that keeps the normal law.

### 10.5 The limit

For $f_0(x)=\frac1{(2-x)\log2}$, $f_0'=\log2\cdot f_0^2$, so windows of equal probability have equal length in local units. By section 8 $|\sqrt{\operatorname{Var}m/n}-\sqrt{v_L/L}|\le\sqrt{C/L}$ for large $n$. So $v_L/L$ converges to a number $v$, and $v>0$ by section 7. For a general $f$ the lengths in local units lie between two multiples of $L$, and the sum over the windows gives the same $v$.

### 10.6 Finitely many smooth pieces

A short part of a piece becomes, after a change of units, a part of a density of the old class (`exists_zoom`). Windows that contain a break add $O(n^{2/3})$ to the variance.

### 10.7 Smooth pieces and critical points

Take zones of length $\vartheta$ around the critical points. By Lemma C7 below they add at most $C\vartheta n$ to the variance, and 10.6 applies outside. Let $n\to\infty$, then $\vartheta\to0$.

## 11. Kinks and critical points

**Kinks.** Section 9 asks for cuts. The forced knot needs a slope in the block only. To exclude long bins without a slope of one sign, cut a bin of length $H$ (in units) into $J$ equal parts: the bias falls from at least $\beta H^3$ to $S^2H^3/J^2$, and the noise rises by at most $CJ^2H$ (`Ready.no_long`). Every long block contains a steep block, and a cut of the inner block is a cut of the long one, since with probability at least $\frac12$ the path between them stays in a cone (`Kinked.hasCutter`).

**Critical points of finite order.** Let $|f'|$ have the size $|x-x_0|^\alpha$ near $x_0$. Put dyadic shells $D_j$ at distance $\vartheta_j=2^{-j}\vartheta_0$ around $x_0$, and let $Z_j$ be the zone of radius $\vartheta_j$.

* *Scaling* (`Zoomed`). With $M_j=\lceil2^{\alpha j}\rceil$ the problem on $Z_j$ for $(f,n)$ is exactly the problem for a density $g_j$ with sample size $M_jn$ on an interval. Filling up $[0,1]$ with steep pieces gives densities $g_j$ with the same bounds for all $j$ (**Lemmas C1 to C3**: `exists_fill`, `exists_outer`, `exists_shell_density`).
* **Lemmas C4 and C5** (`window_variance_unif`, `exists_local_cuts`). The constants of Proposition 8 and of Lemma 5 depend only on the bounds of the density. So they serve all shells at once.
* **Lemma C6** (`outer_defect`). Let $\ell=\log^4n$. Leaving out the middle part $[y_1,y_2]$ of a window changes the count by a variable with fourth moment at most $C(T^2(y_2-y_1)+\ell T)^4$, if there are cuts next to it.
* **Lemma C7** (`zone_variance`). $\operatorname{Var}m(Z_J)\le C\vartheta_Jn$ for $n\ge n_0(J)$, with $C$ independent of $J$. *Idea.* Shell $j$ has a standard deviation of at most $C\sqrt{\vartheta_jn}$, which is summable. The defects between shells are of smaller order. Stop at $2^j\approx n^{1/(4+2\alpha)}$, where the envelope of Lemma 6 for $g_j$ is $o(\sqrt n)$. The envelope alone, without shells, gives only $C\vartheta^2n^{4/3}$.
* **Lemma C8** (`Bumpy.variance_low`). The lower bound of section 7 holds on one interval between the zones that has a fixed share of the bins. The rest is independent of it up to small defects.
* **Lemma C9** (`Bumpy.exists_approx`). In section 6.3 cut at two points outside the zones, with three parts of probability at most $\frac12$, and not at the median. For a symmetric bump the median is the critical point, and the defect there is too large.

**What this route does not reach.** For critical points of infinite order, such as $f'\approx e^{-1/y}$, the shells have lengths of order $j^{-2}$, and $\sum_j\sqrt{|D_j|}$ diverges. Then one needs that the covariances of the shells decay, and equal parts no longer lower the bias of a long bin. This case is proved by another route, see [normal-limit.md](normal-limit.md).

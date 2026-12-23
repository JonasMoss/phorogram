# Plan: every theorem on the unit interval in Lean, then grids

Everything here is for $f\in H^1[0,1]$, a density, with zeros and flat pieces allowed. Statements and proofs are in the linked notes. [theorems.md](theorems.md) has the full list, [COUNT-LEAN.md](../COUNT-LEAN.md) what is verified. "Written" below means a proof in a note, read by a second agent unless said otherwise. No human has read them.

$T=n^{1/3}$, $L_*$ is the oracle loss, $m^\pm$ the extreme numbers of occupied bins, $p_k=e^{-k}k^{k-1}/k!$.

## 1. Where we are

| # | Statement on $[0,1]$ | Written | Lean |
|---|---|---|---|
| 1 | $\mathbb Em^\pm\asymp n^{2/3}$ for every nonuniform $f$ | yes | **yes** |
| 2 | Any pilot with risk $o(n^{-2/3})$, projected onto linear splines, has the oracle's risk up to $o(n^{-2/3})$ and $O(n^{2/3})$ bins. A cross-validated spline is such a pilot | yes | **yes** |
| 3 | $n^{2/3}\,\mathbb EL_*\to C\int(f\lvert f'\rvert)^{2/3}$ | [yes](sharp-risk-lean.md) | **yes**, also for the pilots in 2 |
| 3b | The same limit on every grid with $G/T\to\infty$, and for one rule from the sample with at most $\omega_nT$ bins, any $\omega_n\to\infty$ | section 4 | **yes** |
| 3c | The same for every set of allowed knots without gaps longer than $o(n^{-1/3})$, uniformly, so also for knots chosen from the sample. Also on $\mathbb R$ for every density in $H^1(\mathbb R)$ | [yes](any-knots.md) | **yes** |
| 4 | $m^\pm/n^{2/3}\to\kappa\int(f\lvert f'\rvert)^{1/3}$ in $L^1$ | [yes](sharp-count-lean.md) | **yes** |
| 5 | Contents: $\sum_k\lvert D_k/m-p_k\rvert\to0$ in probability, for the oracle, for every pilot with (P') and (D), and for the cross-validated spline, uniformly over all fits within $o(n^{-7/3})$ | [yes](sharp-count-lean.md) | **yes** |
| 6 | 4 for every pilot with (P') and (D), all fits within $o(n^{-7/3})$ | [yes](sharp-count-lean.md) | **yes** |
| 7 | 3 to 6 at once for one rule from the sample, a fit to the cross-validated spline (`data_driven_count`) | follows | **yes** |
| 8 | 4 and 5 almost surely | [yes](count-almost-sure.md) | **yes**, with the sharp loss (`oracle_loss_ae`, `oracle_count_ae`, `oracle_contents_ae`), also for pilots that are close almost surely. For the cross-validated spline and one rule from the sample: `data_driven_ae` |
| 9 | Grid, $G/T\to\lambda$: $m_G^\pm/T\to\lambda\int\psi(f'^2/(\lambda^3f))$ if $f>0$ almost everywhere, and the risk for every density | [yes](grid-general.md) | **yes** |
| 10 | Grid, $T\le G\le n^{3/4}$: $m_G^\pm\asymp n^{4/15}G^{1/5}$ if $\inf f>0$ | [yes](grid-law.md) | **yes** |
| 11 | Table of tolerances | [linear density](tolerance.md), [general $f$](tolerance-general.md) | the row $\tau=\delta n^{-2/3}$ (`needed_sure`) |
| 12 | $\operatorname{Var}m\sim vn$ and the normal limit | [yes](variance-all.md), [refereed](../reviews/variance-all-referee.md) by a second agent, for every bounded density that is piecewise convex or concave with finitely many pieces and constant on no interval. Open for general $H^1$ | **done** for $f>0$ with slope of one sign between $1/\Lambda$ and $\Lambda$: `count_normal` in [CountClt](../lean/CountClt.lean), order of the variance and normal limit ([proof](clt-lean.md)). Also for finitely many steep pieces, for example a tent (`count_normal_kinked`). $\operatorname{Var}m/n\to v$ with one $v>0$ if the pieces are $C^1$ with $f'\ne0$ (`count_clt_normal`). **count_normal_bumpy**: $cn\le\operatorname{Var}m\le Cn$ and the normal limit of the standardized count for every $f>0$ on $[0,1]$ with two derivatives and $f''\ne0$ where $f'=0$ (`bumpy_of_deriv`), so with any number of smooth peaks, and for critical points where $|f'|$ has the size $|x-x_0|^\alpha$, $\alpha>0$, on both sides ([proof](clt-class-lean.md)). Example: $1-\frac12\cos2\pi x$ (`count_normal_cos`). **count_clt_smooth**: there is one $v>0$, the same number as above, such that $\operatorname{Var}m/n\to v$ and $(m-\mathbb Em)/\sqrt{vn}\Rightarrow N(0,1)$ for every $f>0$ on $[0,1]$ with two derivatives and $f''\ne0$ where $f'=0$. |
| 13 | $\sqrt{n/b}\int\sqrt f\,\Phi(nb^3f'^2/f)$ for Gaussian pilots | [yes](limit-law.md) | no |

## 2. Order of work

**First: 4, 5, 6, 7.** Item 3 is done. This closes `compact_joint` and `cv_hats_joint` in [general-pilots-lean.md](general-pilots-lean.md). The final statement is one theorem: one rule, computed from one sample, with the oracle's risk constant, number of bins and contents, for every nonuniform density in $H^1[0,1]$.

**Second: 9 and 10, and grids beyond that.** See section 4.

**Third: 8, 11.** Item 8 needs concentration, not new structure.

**Later: 12, 13.** Both are long. Item 12 is not finished on paper for this class.

## 3. The count and the contents (4 to 6)

*Do 5 and 6 through one local statement.* Work on blocks of length of order $T^{-1}$, as for the risk. Call a block good if $f$ is nearly affine on it, $f\lvert f'\rvert$ is bounded away from 0 and the pilot's slope is close to $f'$. The contents proof for the linear density needs a tube lemma, a lower count bound and local gain identities. The first does not depend on $f$. The other two should hold on good blocks with constants that depend on the block's parameters only.

*What differs from the risk.* The risk is a sum of block costs, so rounding errors are cheap. The count is not a cost: two fits with nearly the same loss can have different counts. So the proof needs comparison of **contact sets**, not of losses. A mesh argument with a fixed number of cells per block cannot work, since a block has about $T$ bins.

*Questions for the design.*

1. The definition of $\kappa$. It should mention no density, as $C$ does. Candidates: the limit of the count for the linear density, or a Poisson problem on a long interval. Which one gives existence of the limit with the least work?
2. Whether exact optimality on a good block, given its end knots, gives the count up to $o(T)$ regardless of the end knots.
3. Whether a coupling of a good block of $f$ with a block of the linear density replaces every weak limit.
4. Which parts of `BorelCounts` and `H1Counts` can be reused with a general $f$ and a pilot.
5. The blocks that are not good: `H1Counts` bounds their share of the count for the oracle. The same is needed for all near-fits to a pilot.

## 4. Grids

**Risk, $G/T\to\infty$: verified in Lean.** The best histogram on the grid $\{i/G_n\}$ has the risk constant of the oracle for every $G_n$ with $G_n/T\to\infty$ (`grid_sharp_risk`). *Proof.* Take the best mesh partition of each block in [sharp-risk-lean.md](sharp-risk-lean.md), with $N\approx T/q$ blocks of $q^2$ cells for a fixed $q$, and round every knot down to the grid. A knot moves by at most $1/G$. The squared bias grows by at most $(\text{length}/G)\int f'^2$ per bin. The count between a knot and its rounded version has variance $O(1/(nG))$, and the knots of the mesh are fixed in advance, so no supremum is needed. Both errors are $O_q(T/G)$ relative to the risk. Then let $q\to\infty$. The grid need not fit the blocks.

**Which partitions should be allowed?** For a family $\mathcal P$ let $L_{\mathcal P}$ be the smallest loss over $\mathcal P$. An oracle that also chooses $\mathcal P$ is the unrestricted oracle again. Two versions of the question have content.

* *A fixed family.* The grid with $G_n$ cells has the sharp risk for every density at once as soon as $G_n/T\to\infty$, so to first order no choice is needed. The grid need not be uniform or fixed: every set of knots without a gap longer than $o(n^{-1/3})$ will do, also one chosen from the sample ([any-knots.md](any-knots.md)). The best fit to a cross-validated spline on that grid has it too, and at most $G_n$ bins (`grid_pilot_sharp` with `cvSpline_risk`; `few_bins_sharp` says only that such a rule exists).
* *The smallest number of bins within a tolerance*, $K_\tau(X)=\min\{\lvert B\rvert:L(B)\le L_*+\tau\}$. For $\tau=\delta n^{-2/3}$ it is at most $\omega_nT$ with probability tending to one (`binsNeeded_small`), while histograms close enough to $L_*$ have order $T^2$ bins. For $\tau=\delta n^{-2/3}$ with small $\delta$ it exceeds any given multiple of $T$, and $L_{K_n}/L_*\to1$ if and only if $K_n/T\to\infty$ (`threshold_iff`). *Not in Lean:* its order $(n/\tau)^{1/5}$ for smaller $\tau$, see [tolerance.md](tolerance.md).

**Risk, $G/T\to\lambda$: verified in Lean** (`grid_critical_risk`). The limit is $\int(f\lvert f'\rvert)^{2/3}\,C\bigl(\lambda^{-1}(f'^2/f)^{1/3}\bigr)dx$, where $C(\delta)=\inf_m A(m,\delta)/(m\delta)$ in the notation of [sharp-risk-lean.md](sharp-risk-lean.md) and $C=\inf_\delta C(\delta)$.

**Count.** In increasing difficulty:

1. Item 9 is verified in Lean (`grid_critical_count` in `GridGeneral`). The limit problem lives on $\mathbb Z$ with Gaussian weights. Forced sites cut it into finite pieces, so a central limit theorem for finitely many counts is enough.
2. Item 10 is verified in Lean for $\inf f>0$ and $G\le n^{3/4}$ (`grid_count_order` in `GridH1`).
3. *Open on paper.* The constant for $T\ll G\ll n^{3/4}$: is $m_G^\pm\sim c_*\,n^{4/15}G^{1/5}\int(f'^2/f)^{4/15}$? It needs $\psi(\theta)\theta^{-4/15}\to c_*$ as $\theta\to0$, then uniformity in $\theta$. The missing step is named in [grid-law.md, section 9](grid-law.md#9-quoted-heuristic-open): different fits must merge near a zero of the limit curve.
4. For linear $f$ the order $n^{4/15}G^{1/5}$ of $m_G^-$ holds up to $G\asymp n^{8/9}$ ([grid-general.md](grid-general.md), Theorem D1). *Open on paper.* The order for $n^{8/9}\ll G\ll n^2$. The upper bound is known, and the lower bound is off by at most $n^{1/30}$ and a logarithm.
5. Finitely many zeros of power type are allowed in item 10 ([grid-general.md](grid-general.md), Theorem D3). In Lean: the lower bound for every nonuniform density, with no condition on the zeros (`grid_lower_mean`), and both bounds for powers $\alpha<2$ (`grid_count_order_zero`). For powers $\alpha\ge2$ the range of $G$ is shorter. *Open on paper.* A sharp condition on the zeros. The condition cannot be dropped.
6. Pilots on grids: the count of the fitted histogram when $f$ is replaced by a good pilot.
7. Placement of a given number of grid points, and stress tests for the pilot: [placement.md](placement.md). Simulations after the proofs.

## 5. Rules

* One theorem per claim, constants defined before $f$, no hypotheses that are only there for the proof.
* Each design is read by someone who did not write it before any agent formalizes it. Each final statement is compared with its note afterwards.
* A result proved from an assumed limit says so in its name.

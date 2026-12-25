# Lean plan for tame densities

*By an AI agent. A plan. Stages 0, 1, 2, 4 and 5 (`oracle/lean/TameBins`) and stage 3 (`oracle/lean/Rigid`) are done, and so is goal 2 below, the normal limit (`normalLimit` in `oracle/lean/TameBins/NormalLimitAll.lean`). Line counts are estimates. The shortcuts in section 3 are new, and nobody has refereed them.*

Goal: the theorems on tame densities in [main-theorems.md](main-theorems.md) (sections 1, 6, 7) in Lean. The written proofs are [contents-tame.md](contents-tame.md) = [CT], [normal-limit.md](normal-limit.md) = [NL], [unbounded-densities.md](unbounded-densities.md) = [U], [count-gap.md](count-gap.md) = [CG], and their sources [variance-all.md](variance-all.md) = [A], [variance-tails.md](variance-tails.md) = [T], [variance-general.md](variance-general.md) = [V]. All are refereed.

## 1. The final statements

Let $f$ be a tame density on an interval, the half-line or the line. $m^-\le m^+$ are the least and the greatest number of occupied bins of the best histograms.

1. **Contents and count.** If $f$ is not a step density, the shares of the bins with $k$ observations converge to a law $\pi^{(p)}$ that depends on one number $p$. If $I(f)<\infty$, then $m\sim\kappa I(f)n^{2/3}$ and the law is Borel(1).
2. **Normal limit.** $(m^--\mathbb Em^-)/\sqrt n\Rightarrow\sigma G$ and $(m^+-\mathbb Em^+)/\sqrt n\Rightarrow\sigma G+\sum_k\sqrt{p_k}(R_k-\sqrt{\pi/2})$, $\sigma^2=vP\{f'(X)\ne0\}$.
3. **Gap.** $(m^+-m^-)/\sqrt n\Rightarrow\sum_k\sqrt{p_k}R_k$, jointly with 2.

## 2. How to say "tame" in Lean

Mathlib has definable sets, but no o-minimal structures. So each theorem gets two layers.

* **Layer 1, by shape.** The theorem is proved for a class given by plain conditions: finitely many pieces, on each of which $f$ is constant or $C^2$ with $f'\ne0$ and convex or concave, and at each end or pole a limit of $\theta=t|f'|/f$. No logic is needed. Named densities are checked directly: normal, Cauchy, exponential, Gamma, Beta, and $c/(x\log x(\log\log x)^2)$.
* **Layer 2, tame.** Define an o-minimal expansion of the real field in the sense of van den Dries: a family of sets in each $\mathbb R^m$, closed under Boolean operations, products and projections, that contains the graphs of $+$ and $\times$ and the order, and whose sets in $\mathbb R$ are finite unions of points and intervals. Prove the monotonicity theorem and its $C^2$ version. Then every definable density is in the class of layer 1.

What stays outside Lean, and is quoted from the literature in the text:

| Fact | Used for |
|---|---|
| The field of reals with $\exp$ is o-minimal (Wilkie), and so is the standard structure | That layer 2 is about something. The named densities in layer 1 do not need it |
| Every o-minimal expansion has a larger one with $\exp$ and antiderivatives (Speissegger) | Nothing in Lean, if the theorem on $\pi^{(p)}$ assumes that $\exp$ is definable. The finite case, the normal limit and the gap for light tails need the field only |
| In the standard structure functions of one variable are analytic off finitely many points | The gap at very heavy tails and poles. In Lean this is a hypothesis on the structure |

## 3. What is there, and three shortcuts

**There.**

* Count and contents for $f\in H^1[0,1]$, almost surely (`oracle_count_ae`, `oracle_contents_ae`), and on the line in probability if $f\in H^1$ has monotone tails and a moment (`line_count_law`). The proof on the line works window by window: `window_law` on finitely many windows, and `flat_piece` for what is left.
* Normal limit for positive densities on $[0,1]$ with smooth pieces and critical points of finite order (`count_clt_peak`, `count_clt_analytic`): forced knots (`forced_knot`), rows of blocks with cuts (`exists_local_cuts`), Efron and Stein, windows, passage to fixed $n$, and a limit theorem from approximations (`normal_limit`).
* For the uniform density the exact law of $m^+$ (`uniform_oracle_tail`).

**Not there.** Jumps, poles, a loss for $f\notin L^2$, measurability of the counts on the line, zeros and infinite ends in the normal limit, the greedy rule, rigidity, the Rayleigh limit.

**Shortcut 1. The laws for $p<\frac32$ need the easy kind of block only.** [T] uses A-blocks (many observations, a V-shaped path) and B-blocks (one observation after a long gap). In [CT] take $K_0=M$ in the B-blocks, for the fixed $M$ of section 7 there. [T, section 4] allows every $K_0$, with $G_0$ depending on it. Then all of $\{\lambda\le M\}$ consists of B-blocks. On $\{\lambda>M\}$ only the upper bound $C\int\lambda^{2/3}du$ for the mean is used, and `flat_piece` is this bound for one piece.

**Shortcut 2. The Rayleigh limit without local time.** On a flat piece the count is close to $\int\rho_\eta(W-\lambda)$, a functional of the path. For the uniform density the count is close to the same functional, and its exact law is in Lean. So the two limits agree, and the Rayleigh law comes from `uniform_oracle_tail`. Brownian local time is not needed.

**Shortcut 3. The gap has a first case that uses what is there.** For $f$ positive and smooth on $[0,1]$ the forced knots are in Lean. With Lemmas 1 to 3 of [CG], which are deterministic up to Rademacher's theorem (in Mathlib), this gives $m^+-m^-=o(\sqrt n)$, and uniqueness of the best histogram with probability tending to one if $f$ is strictly monotone and convex or concave.

## 4. Stages

| Stage | Result | Needs | Lines (thousand) | Risk |
|---|---|---|---:|---|
| 0 | Class of layer 1, loss $\int H^2-2\int Hf$, counts and their measurability, all final statements | | 2 to 3 | low |
| 1 | **Tame implies the class of layer 1** | 0 | 3 to 5 | low |
| 2 | **Count and Borel law for tame $f$ with $I(f)<\infty$**, in probability | 0 | 5 to 8 | low |
| 3 | **Uniqueness, and $\mathbb E(m^+-m^-)\le n^{1/2-\varepsilon}$**, for smooth positive $f$ on $[0,1]$ (done) | | 4 to 6 | medium |
| 4 | **The sparse law, $p=1$** | 0 | 7 to 10 | medium |
| 5 | The laws $\pi^{(p)}$ for $1<p<\frac32$ | 4 | 6 to 9 | medium |
| 6 | Forced knots in every tame piece: critical points and zeros of any order, infinite ends, poles | 0 | 12 to 18 | high |
| 7 | **Normal limit for every tame density**, with the Rayleigh terms | 6 | 10 to 15 | medium |
| 8 | **Gap for every tame density**, jointly with 7 | 3, 6, 7 | 5 to 8 | medium |
| 9 | Stages 2, 4, 5 almost surely, and $p=\frac32$ with $I(f)=\infty$ | 2, 5 | 8 to 15 | high |

Total: about 60,000 to 100,000 lines. For comparison, `oracle/lean` has 336,000 now, and the normal limit on $[0,1]$ has 30,000.

**Waves.** (a) Stage 0, together with stage 3, which does not depend on it. (b) Stages 1, 2, 4. (c) Stages 5 and 6. (d) Stages 7, 8, 9. Each stage in bold is a theorem that stands alone, so we can stop after any of them.

## 5. The stages in detail

**Stage 0.**

* `Shape f`: a finite set $Z$, and on each interval between neighbours $f$ is zero, constant and positive, or $C^2$, positive, with $f'\ne0$ and $f''$ of one sign. At each infinite end and on each side of a pole $\theta$ has a limit in $[0,\infty]$.
* Cost of a bin $(c^2-2cnP)/h$. Equality with the present loss up to a constant if $f\in L^2$.
* The best histograms are attained as limits, with left and right counts at knots. Equality with the present `loCount` and `hiCount`.
* All final statements as Lean definitions, with examples that are in the class and examples that are not. A second agent [has read them](../reviews/tame-goals-reading.md) against the notes. Two were made stronger: convergence includes the first two moments, and the Borel law for $I(f)<\infty$ needs no condition on logarithms.

**Stage 1.** Done, in 1,176 lines: `tame_shape`, `tame_logShape`, `tame_gapEnds`. The structure is a first-order structure on $\mathbb R$ in the sense of Mathlib, in which $<$, $+$ and $\times$ are definable and definable subsets of $\mathbb R$ have a finite frontier. The full monotonicity theorem was not needed: a definable function is monotone on some part of each interval, so it is differentiable somewhere in it, and the set of such points is definable, so all but finitely many points belong to it. No example of such a structure is proved in Lean, since Mathlib has neither the theorem of Tarski nor that of Wilkie. The plan was:


* The structure, definable functions, composition, limits, derivative.
* Monotonicity theorem, following van den Dries, chapter 3. $C^2$ version: the points where a definable function of one variable is not $C^2$ are finitely many.
* $\theta$ has a limit, and integrability gives $\theta_*\ge1$ at infinite ends and $\theta_*\le1$ at poles.

**Stage 2.** Done, in about 5,800 lines: `count_law` and `tame_count_law` in [CountMain](../lean/TameBins/CountMain.lean), from the four parts in [CountInterface](../lean/TameBins/CountInterface.lean). The named densities and the moment condition are in [NamedMain](../lean/TameBins/NamedMain.lean) and [MomentMain](../lean/TameBins/MomentMain.lean). The proof of the moment condition needs no shells: $(f|f'|)^{1/3}$ is the geometric mean of $u^qf$, $tu^q|f'|$ and $1/(tu^{2q})$ with $u=|\log t|$, and all three are integrable at an end. The plan was: [CT, section 2] and the proof of `line_count_law`.

* Shells: $\sum_jw_j^{2/3}<\infty$ from $I(f)<\infty$ and the limit of $\theta$.
* `flat_piece` and `cut_cheap` for $f$ that is in $H^1$ only near the window. Short intervals around jumps, zeros and poles hold few bins.
* The four named families as corollaries, with $\mathbb E\,\ell(X)^q<\infty$, $q>\frac12$, as a sufficient condition.

**Stage 3.** New proof in [gap-smooth.md](gap-smooth.md), shorter and stronger than [CG, sections 2 and 3] for positive $C^2$ densities on $[0,1]$.

* Common knots with nonzero force. The proof does not use that the least loss is Lipschitz.
* Rigidity between common knots, without convexity.
* Shared knots from the cuts of the normal limit.
* The best histogram is unique with probability at least $1-Ce^{-cn^{1/6}}$ if $f$ is strictly monotone. $\mathbb E(m^+-m^-)\le n^{1/2-\varepsilon}$ if $f$ has finitely many local extrema of finite order.

**Stage 4.** Done, in about 9,400 lines: `sparse_law`, `tame_sparse_law` and the example `logLog_sparse`. The proof is new and shorter than [CT], since the claim is only in probability: [sparse-lean.md](sparse-lean.md), with [two](../reviews/sparse-lean-referee-a.md) [reports](../reviews/sparse-lean-referee-b.md). It needs neither B-blocks with bounds for every $K_0$ nor [U, Lemma 4]. The plan was: [CT, sections 3, 5, 7] with $p=1$.

* B-blocks at infinite ends and critical poles, for every $K_0$: [T, Lemma 4], [U, Lemma 4], runs without a cut.
* The greedy rule: law of the bin size by the hitting time theorem. The identity $\sum q_k=1$ and the mean $2e^{-1/2}$. Done, in 2,479 lines (`TameBins/Greedy*.lean`), with the law of large numbers for the bins, also for windows of a Poisson sample (`gapLaw_size`, `greedy_points`, `greedy_window`). The proof is a recursion for the law of the time left and needs neither the hitting time theorem nor the tree function.
* Best histograms are greedy between two cuts if $\lambda$ is small (Lemmas 8 and 9).
* Concentration over cells. Here the Poisson part of `CountClt` can be used.
* $m\sim\frac{\sqrt e}2nP(\text{far out})$. Example: $c/(x\log x(\log\log x)^2)$ has $\frac{\sqrt e}2cn/\log n$ bins.

**Stage 5.** Done, in 11,300 lines: `low_contents_law`, `tame_low_law`. It follows a newer and shorter plan, [contents-lean.md](contents-lean.md). The case $p=\frac32$, $I(f)=\infty$ of stage 9 is done too, in 8,400 lines more, and with it the full contents law: `contents_law`, `tame_contents_law`. The number of bins has one formula in all cases, `Total.total_law`, in 3,200 lines more ([one-formula.md](one-formula.md)). The first plan was: [CT, sections 4 and 7].

* The Poisson process with intensity $\lambda dx/x$: windows, $\psi_k(\lambda)$.
* Uniqueness for almost every $\lambda$ (Lemma 5): analytic chains, and that the zero set of an analytic function of two variables is a null set. I did not find the last fact in Mathlib.
* Regular variation: only the parts of Karamata's theorem that are used. Continuity of $\pi^{(p)}$ for $1\le p<\frac32$.

**Stage 6.** [A, sections 3 to 6], [T, sections 3 to 5], [U, sections 3 to 6], [V, Lemma 5].

* No bin contains a fixed interval on which $f'\ne0$, off an event of probability $Cn^{-9}$.
* The forced knot for a convex or concave piece, with units that change along the piece. The present `forced_knot` allows slopes in $[1,\Lambda]$, so the path lemma is there. New are the rows of blocks near critical points of infinite order, near zeros, and in the ends.
* Mild poles and critical poles.
* **This is the main risk.** [A] is long and has thresholds like $\log^{30}n$. First a paper version for tame $f$ only, where $\theta$-like limits exist at every special point. It may be much shorter than [A]. If so, refereeing it first pays.

**Stage 7.** [NL, section 3].

* Variance of the bins outside finitely many windows is at most $\varepsilon n$. Then `normal_limit`.
* Flat pieces: [V, Lemma 10] and shortcut 2. Joint limits by independence over disjoint intervals.
* Passage to fixed $n$.

**Stage 8.** [CG, section 4], and [Lemma M](../reviews/count-gap-heavy-tails.md) and [M*](../reviews/unbounded-densities-referee.md) for the heaviest tails and poles. The case with a positive moment comes first and needs neither.

**Stage 9.** The almost sure versions follow the present `AlmostSure` files, made local. *The contents for $p=\frac32$ with $I(f)=\infty$ are done, see stage 5. The first estimate was:* For $p=\frac32$ with $I(f)=\infty$ the count law on $[0,1]$ is needed for a sequence of densities that converges in $C^1$. The present proof is for one fixed density. This corner is the one with the least gain for its price.

## 6. Rules

* Statements first. No proof starts before a second agent has compared the Lean statement with the note.
* Each shortcut gets a paper proof and a referee before its stage starts.
* A stage counts as done when the build passes, the check file shows only the three standard axioms, and [COUNT-LEAN.md](../COUNT-LEAN.md) and the theorem pages say what is proved.
* If a written proof turns out to be wrong or incomplete, the note is corrected in the same commit.

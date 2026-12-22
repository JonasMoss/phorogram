# Settling the count law

Work plan for the conjectures in [count-law.md](count-law.md).

| Track | Question | Output | Success means |
|---|---|---|---|
| A. Borel | Is the [Borel sketch](../reviews/borel-review.md) correct for the linear density? | `borel-law.md` | Complete proof, or the exact step that fails |
| B. Densities | Order $n^{2/3}$ and Borel contents beyond $1/2+x$ | `general-densities.md` | Theorem for piecewise $C^1$ or $H^1$ densities with $\inf f>0$, then zeros and tails |
| C. Mean | Does $\kappa$ exist, with $\mathbb E m\sim\kappa I(f)n^{2/3}$? | `mean-constant.md` | Proof, or reduction to one clearly stated lemma |
| D. Variance | Is $\operatorname{Var}m\sim vn$ with universal $v$, and is there a CLT? | `variance-clt.md` | Proof, reduction, or refutation |
| E. Numerics | Does one local model predict all densities? | `local-model.md`, `sim/localmodel/` | $\kappa$, $v$ and finite-size corrections with errors |
| F. Lean | Machine-check the ingredients of A | `BorelCounts/`, `BorelCounts.lean` | Compiled lemmas, standard axioms |

**Second round.** The target statements are in [theorems.md](theorems.md).

| Track | Question | Output |
|---|---|---|
| G. One condition | Theorems A and B under (T) alone, in $L^1$ and almost surely | `limit-theorem.md` |
| H. Variance | Theorem C for general densities, with its exact condition | `variance-general.md` |
| I. Tails | Necessary and sufficient tail condition for order $n^{2/3}$, unimodal $f$ | `tail-criterion.md` |
| J. Tolerance | Counts between tolerance $n^{-3}$ and $o(n^{-2/3})$, and on grids | `tolerance.md` |
| K. Variance tails | Theorem C under (T) alone, or the exact condition | `variance-tails.md` |
| L. Variance in $H^1$ | Theorem C for every $f\in H^1[0,1]$ with $f'\ne0$ almost everywhere | `variance-h1.md` |
| M. Attainment | Does the histogram built on a kernel pilot have the oracle's count and contents? | `attainment.md` |
| N. Lean, tails | Machine-check the elementary lower bounds $n^{1/p}$ and $n/\log n$, then the step from pilot error to oracle risk. **Done** | `TailCounts/`, `TailCounts.lean` |
| O. Grids | Count on a uniform grid for general $f\in H^1[0,1]$: limit for $G\sim\lambda n^{1/3}$, order $n^{4/15}G^{1/5}$ above that | `grid-law.md` |
| P. Lean, order in $H^1$ | $cn^{2/3}\le\mathbb Em^-\le\mathbb Em^+\le Cn^{2/3}$ for every non-uniform $f\in H^1[0,1]$. Constants may depend on $f$. **Done** | `H1Counts/`, `H1Counts.lean` |
| R. Lean, upper bounds on the line | $\mathbb Em^+=o(n)$ for every $f\in H^1(\mathbb R)$, then upper bounds that match the heavy-tail lower bounds, and order $n^{2/3}$ on the line. **Done**, except the upper bound for monotone tails with only a moment | `LineUpper/`, `LineUpper.lean` |
| S. Lean, grid law | For $f=1/2+x$ on a uniform grid of $G$ cells: $c\,n^{4/15}G^{1/5}\le\mathbb Em_G^-\le\mathbb Em_G^+\le C\,n^{4/15}G^{1/5}$ for $n^{1/3}\le G\le n^{3/4}$. **Done**. The lower bound in probability has a constant that depends on the failure probability | `GridCounts/`, `GridCounts.lean` |
| Q. Lean, rates and pilot | No universal sublinear rate, the ladder $n/\log_kn$, and the kernel estimate's error $o(n^{-2/3})$ for $s>1$. Also the inclusion $H^{1+a}$ and step densities on the line (`LineSteps/`). **Done** | `RateLadder/`, `KernelPilot/` and their `.lean` files |
| Referees | `compact-h1-counts.md`, `count-almost-sure.md`, `heavy-tail-counts.md` | `*-referee.md` |
| Referees | Main theorems and risk attainment, `tolerance-extension.md` | `main-referee.md`, `tolerance-extension-referee.md` |
| Referees | `variance-h1.md` | `variance-h1-referee.md` |
| Referees | `grid-law.md` | `grid-law-referee.md` |
| Referees | `attainment.md` | `attainment-referee-a.md`, `attainment-referee-b.md` |

A finished proof is then read by a fresh referee before its status changes in `count-law.md`.

## Rules for every track

- Create and edit only your own output files. Everything else in this folder is read-only.
  Report errors in other files, do not fix them. If you need another track's result, state it as an assumption.
- Separate **proved**, **assumed** and **heuristic** explicitly. A precise gap is a good result. A proof that hides one is not.
  Before finishing, attack your own argument: look for quantifier order, uniformity over
  data-dependent partitions, conditioning on the sample size, ties, and knots at observations.
- Check key identities and inequalities numerically where this is cheap.
- Prefer formulas to prose. Short notes, plain language, notation as in `count-law.md`.
- Processor use: tracks A to D use at most one thread, E at most eight, F, N, P and Q one Lean process at a time in total.
  Memory is scarce (about 4 GB free in total): E stays below 1 GB, others below 300 MB.
  Aim for scripts of about a minute. Stop only processes you started.
- Python has no numpy. R is at `/c/Program Files/R/R-4.5.2/bin/Rscript.exe`, without ggplot2.
  For C++ put `/c/rtools45/x86_64-w64-mingw32.static.posix/bin` on the path and use
  `g++ -O3 -fopenmp -static`. Never `-march=native`, which crashes here.
- No pushing, no publishing, no uploads. Put no personal details in files or web requests.
  Temporary files go to the scratch folder named in your task.

## Sources

[Bin-count draft](../note/count-growth.tex) (tube lemma, split formula, both bounds) ·
[its audit](../note/count-audit.tex) · [Lean scope](../COUNT-LEAN.md) ·
[step densities](step-counts.md) · [Brownian problem](brownian-constant.md)

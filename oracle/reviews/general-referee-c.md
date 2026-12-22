# Referee report C on `general-densities.md`, section 9

Scope: Theorem 6, Proposition 7 and the tolerance statement, with the parts of sections 2, 5 and 6 that they use
(cutting, locality, Lemmas 1–3, equations (4) and (6)). [C] is `mean-constant.md`.

## Verdict

| Claim | Verdict |
|---|---|
| Proposition 7 | **Correct, given [C].** Three wording repairs |
| Theorem 6 | **Correct, given [C].** |
| Tolerance $\eta_nn^{-3}$ under the stated condition | **Correct.** Some such condition seems to be needed (remark below) |
| Named densities | Hypotheses hold for all of them |

I found no fatal error and no gap. I tried to break the localization at the ends of $J$, the use of the global infimum, and (6) on the complement. All three hold.

## Issues

| # | Where | Severity | Issue and repair |
|---|---|---|---|
| 1 | Prop. 7, steps 3, 5 | Minor | An observation exactly at the knot $a$ belongs to the bin starting at $a$, with $X_-=0$. So $S_J$ should count jumps in $[a,b)$, not $(a,b)$. The effect is at most one |
| 2 | Prop. 7, step 3 | Minor | [C, Theorem 2] is stated for *fits* on $[0,T]$, but $\bar u$ is not a fit. Say that its proof uses only absolutely continuous curves with a common energy bound, and that the family is empty off $\Omega_n$ |
| 3 | Prop. 7, step 4 | Minor | The limit in $L^2$ is taken for $\int_{TF(J)}\rho_{a'}(X)$, which does not involve $\omega$. Say this: for each $\omega$ the limsup of the $L^2$ error is at most $C\omega/a'$, so it is zero. As written, "$n\to\infty$ and then $\omega\to0$" could suggest an extra limit in the conclusion |
| 4 | Notation | Minor | $a$ is a knot, a bin part and (as $a'$) a tube width. $\omega$ is an end width and $\omega_C$ a function. $R$ is a window radius and an interval |

## What I rederived

**Ends (step 1).** Without a knot in $[j_0,j_0+\omega]$ one bin, possibly unbounded and empty, contains $K_0$ of length $\omega$. Cutting out its middle half $K$ saves at least
$c^2|K|^3/12-C^2|K|^3/(12k^2)$, and every new or remaining part has length at least $c_{\omega,k}$. By (2) all noise is at most $C_{\omega,k}\sup|P_n-F|^2=O_P(1/n)$.
Equation (2) needs nothing about $f$ on the remaining parts, so a pole, a zero or a far tail just outside $J$ does no harm. This holds even if $f\notin L^2$, since only the average of $f$ on a part enters.
The bad event lies in one measurable event $\{C\sup|P_n-F|^2\ge c_\omega/2\}$, the same for all $H$. Off $\Omega_n$, Cauchy–Schwarz with the $L^2$ bound of Lemma 3 gives $o(1)$.

**Optimality on the whole line.** Heights are local, so replacing knots strictly between two knots of $H$ changes $L$ only there. Hence
$L_{[p,q]}(H)\le L_{[p,q]}(\pi)+\tau$ for any knots $p<q$ of $H$ and any $\pi$. This single fact gives the energy bound on $[a,b]$, the ground-state property and the split test.
None of them compares $H$ with an optimal fit *in* $J$.

**Energy (step 2).** I rechecked Lemma 2 (constants 3 and 5), the short case, (4), and its $L^2$ version. End bins are longer than $s_1$ because $s_0\ge|S|X^{-2/3}/4\ge s_1$.
For fixed $J$, $X\asymp n$, so $\mathcal E/T$ is bounded in $L^2$.

**Tube (step 3).** The constant extension adds no energy and keeps $\bar u$ continuous. On $\Omega_n$ the end pieces lie in two fixed intervals, so the last claim of [C, Theorem 2] applies. I rederived its exponent:
depth $j$ gives $T2^{-j/2}(\delta T2^j)^{1/4}T^{3/4}=T^2\delta^{1/4}2^{-j/4}$. The errors $\omega^{1/4}$ and $\omega/a'$ are right.

**Conditioning.** $t=TF(x)$ uses the global $n$, so the random number of observations in $J$ never has to be fixed. Conditioning enters only through moments on leaves and through the local limit of $Z$. $\Pr(J)>1/2$ is harmless,
because each leaf has small probability.

**Random place (step 4).** The expected energy of a window inside $[a,b]$ is at most $2R\,\mathbb E\mathcal E/(TF(J))$. A violation of the ground-state property has positive probability in the limit and gives a gain of order
$1/n$ on that sample, against a tolerance $\eta_nn^{-3}$. So packing is indeed unnecessary. The limit integrates to $\kappa\int_{F(J)}(|f'|/f^2)^{1/3}dv=\kappa I_J(f)$.
The choice of $H_n$ among countably many fits with rational knots is legitimate, because moving knots slightly to the left keeps all counts and moves $L$ continuously.

**Split near $a$ or $b$ (step 5).** Only complete bins between two knots in $J$ are split, so $|f'|\ge c$ with one sign on the whole bin. The two crossings are inside the bin, and their margins give distances at least
$\beta/(2C_0n)$ from its own ends. Whether an end is $a$ or $b$ plays no role. The gain is at least $c_J\beta^3n^{-3}$. For fixed $\beta$ this exceeds $\eta_nn^{-3}$ for large $n$.
A bin of height $H_0>C_0$ holds at most $4nL_{\rm bin}/H_0$ observations, so these bins hold $O(\mathcal E)=O(T)$ in total.

**Order of limits.** $n\to\infty$, $\beta\to0$, $\omega\to0$, $a'\to0$ is consistent. $c_J,C_J$ are fixed throughout, and $\omega/a'\to0$ before $a'\to0$.

**Equation (6).** Correct for every interval $R$, bounded or not.
- $w_{S\cap R}\le w_S$, and Lemma 3 holds for each $S_k\cap R$ whatever happens outside it. The at most two bins without both ends in $S_k\cap R$ are included in its bound.
- Summing over $k$ is legitimate, since only finitely many $S_k$ contain observations of a fixed sample.
- The subdivision: pieces with $V>\varphi/2$ contribute $O(r^{-1/3})$. On the others the bound is $\int_S(2fg_r)^{1/3}$, where $g_r^{1/3}$ is bounded in $L^3$, which gives uniform integrability. The singular part of $f'$ drops out.
- The first bound of Lemma 3 also has the term $X^{3/5}$, which is $o(n^{2/3})$ for each fixed piece.
- The constant is absolute, so finitely many $R_i$ with $\sum I_{R_i}\le\varepsilon$ cost at most $C_*\varepsilon$. The number of $R_i$ may depend on $\varepsilon$, because $n\to\infty$ first.

**Theorem 6.** Under (S) the set where $f$ is locally $C^1$, positive and has $f'\ne0$ is open and carries all of $I(f)$, which is finite. Every occupied bin is counted exactly once, by its first observation.
The case $f'=0$ a.e. follows from (6) alone.

**Tolerance.** Lemma 3 is needed with $\tau>0$ only where $n|S|\psi_S\ge2$. For smaller content the observation count suffices for any $H$. The condition gives $\psi_S/n\ge2/(n^2|S|)\ge\eta_nn^{-3}$ for large $n$, also after intersecting with $R$ and subdividing.

**Remark: a condition of this kind seems necessary (heuristic).** Let $\Pr(X>x)\asymp x^{-\alpha}$. Giving each observation beyond $R$ its own bin changes $L$ by about $R^{-1-2\alpha}$. This is below $n^{-3}$ for
$R\ge n^{3/(1+2\alpha)}$, and there are about $n^{(1-\alpha)/(1+2\alpha)}$ such observations. For $\alpha<1/7$ this is more than $n^{2/3}$. So with tolerance $\eta_nn^{-3}$ the conclusion should fail for very heavy tails,
although Theorem 6 itself (limit $\tau\downarrow0$) holds. The condition as stated covers tails with $\alpha\ge1$ with dyadic pieces.

## Named densities

All are $C^\infty$ off finitely many points, so (S) holds. For $\sum w_k^{2/3}<\infty$ I checked the corollary: on a shell where $f$ is monotone, $\psi=\varphi$, and $w\le2\Pr(\text{neighbour})$.
This works at a pole, where the larger values lie on the inner neighbour, and at a zero, where they lie on the outer one.

| Density | Point | $\delta$ in the corollary |
|---|---|---|
| Normal, logistic, exponential | $\pm\infty$ | any |
| Cauchy, Student($\nu$), Pareto($\alpha$) | $\infty$ | $1$, $\nu$, $\alpha$. Any positive index is allowed. The jump of the Pareto density is harmless |
| Lognormal | $0$, $\infty$ | any. No pole, and monotone near both |
| Beta($a,b$) | $0$, $1$ | $a$, $b$. Poles with small $a$ or $b$ and $f\notin L^2$ are allowed |
| Gamma($a$) | $0$, $\infty$ | $a$, any |

The uniform density is Beta(1,1). It satisfies the hypotheses with $I(f)=0$, and then the theorem says only $m^+=o(n^{2/3})$ in mean.
Numerically the shell sums are finite, for example 5.2 for the pole of Beta(0.05, 2) and 2.2 for a Pareto tail with $\alpha=0.2$.

## Numerical check of the local limit

Independent program: near-minimizers on the whole line with knots at observations, for densities outside the class of [C]. $\tilde X=|\gamma|^{1/3}X$, with sign so that $\gamma>0$, at random places away from the singular points.
In parentheses: standard errors over samples.

| Density | $n$ | samples | $\mathbb E\tilde X$ | $\mathbb E\tilde X^2$ | $\Pr(\tilde X>0)$ | $\mathbb E\rho_{0.4}(\tilde X)$ |
|---|---:|---:|---:|---:|---:|---:|
| Exponential | 4000 | 200 | -0.074 (0.011) | 0.532 (0.016) | 0.498 (0.007) | 0.603 (0.008) |
| Beta(0.3, 1), pole | 4000 | 200 | -0.098 (0.009) | 0.574 (0.017) | 0.495 (0.005) | 0.605 (0.007) |
| Flat, then a jump, then sloping | 4000 | 200 | -0.139 (0.023) | 0.633 (0.043) | 0.472 (0.012) | 0.585 (0.012) |
| The same | 12000 | 40 | -0.064 (0.037) | 0.497 (0.042) | 0.504 (0.023) | 0.607 (0.023) |
| Brownian model (report B, step 0.001) | | 150 | -0.086 | 0.54 | 0.492 | 0.607 |

The exponential and Beta rows agree with the Brownian model. The third row is somewhat off at $n=4000$, where the sloping part has $t$-length only 13, and closer at $n=12000$. This is consistent with the theorem. It tests the local limit and not the bin count,
because these programs are not exact enough for the count.

## Taken on trust

- [C, sections 2 and 3], in particular Theorem 2 with its last claim (I rechecked only the exponent) and the existence of $\kappa$. These belong to another referee. I refereed [C, sections 4 to 6] myself.
- The tube lemma and its moments from the draft, and the Poisson comparison for intervals of probability at most $1/2$.
- Lemma 1 of section 5: I read its proof and found no error, but did not rederive the leaf charging in detail.

## Summary

Proposition 7 and Theorem 6 are correct, given `mean-constant.md`. The localization works because every comparison takes place between two knots of the global fit, and (6) controls the complement with an absolute constant.
The repairs are wording only.

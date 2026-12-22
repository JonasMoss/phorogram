# Referee report A on `mean-constant.md`

Scope: sections 1, 2, 3 and 7, and the interface with section 6.
Theorem 3, Proposition 6 and Corollary 7 are taken as stated. I did not check sections 4 to 6.

## Verdict

**Correct after the minor repairs below.** No fatal error and no gap that needs a new idea.
Given Theorem 3, Proposition 6 and Corollary 7, section 7 proves Theorem 1.
Lemma 1, flagged as most deserving of a referee, is right, including the new cell count.

## Issues

| # | Where | Severity |
|---|---|---|
| 1 | Comparator for densities with jumps (end of section 3) | minor, needs a changed construction |
| 2 | "Uniformly over $G$" (Theorem 1, sections 3 and 7) | minor, ambiguous |
| 3 | Corollary 4 for $\varepsilon>2^{-14}$ | minor |
| 4 | Tail of $\Phi$ beyond $\lvert x\rvert\asymp1$ (Proposition 3) | minor |
| 5 | Last-generation leaves (Theorem 2) | minor |
| 6 | Wording in section 2, Lemma 2 and section 7 | cosmetic |

**1. Comparator.** The text takes $\lceil T\rceil$ equal bins, adds knots at the jumps of $f$, and says $nL/T$ is bounded in $L^2$.
A jump may lie at any distance $w>0$ from an equal-bin knot. The variance term of that sliver has
$$
\mathbb E\,\frac{n(P_n(I)-P(I))^2}{w}\le\sup f,\qquad
\mathbb E\Bigl(\frac{n(P_n(I)-P(I))^2}{w}\Bigr)^2\asymp1+\frac1{nw},
$$
and the second is unbounded as $w\to0$.
For one deterministic $G$ this is harmless, because $O(1)$ slivers with bounded mean vanish in $L^1$ after division by $T$, so uniform integrability survives.
For a bound common to all $G\ge D_nn^2$ it does matter. A sliver of width $1/G$ containing one observation costs $nL=G/n$.

*Repair.* Use about $T$ equal bins separately on each $C^1$ piece, so every width is at least $c/T$, then snap to the grid.
Snapping puts slivers of width at most $1/G$ on the wrong side of a jump and costs $O(n/G)$ each.
The draft's bound, a constant times one plus the squared oscillation of $Z$ on a fixed $t$-interval of bounded length, then covers all $G$ at once and has bounded second moment.
The linear density is not affected.

**2. Uniformity over $G$.**
If the claim is $\sup_{G\ge D_nn^2}\mathbb E\sup(\cdots)\to0$, a worst deterministic $G_n$ suffices and Proposition 6 applies as stated.
If the supremum over $G$ is inside the expectation, the selected $G$ depends on the data, and Proposition 6 must be stated for random $G$ with a deterministic lower bound $G\ge D_nn^2$.
Its grid argument is pathwise and uses only the mesh bound $T/G\le T/(D_nn^2)$, so this looks harmless, but it should be said.
It also needs the common comparator of issue 1.

**3. Corollary 4.** With $\theta=\varepsilon^{1/14}$, the inner trapezoid with ramps $\theta$ and $c_0^-=1-\theta$ exists only for $\theta\le1/2$, that is $\varepsilon\le2^{-14}$.
Leaves at large depth violate this.
*Repair:* for $\varepsilon>2^{-14}$ the claim is trivial, since $\varepsilon S\le Q$, $\int\rho_a(X)\le CQ$ and $a^{1/14}\ge\varepsilon^{1/14}\ge1/2$.

**4. Tail of $\Phi$.** Lemma 1 covers scales $2^i\varepsilon\le2$, but $u(0)$ is unrestricted, so $X/\varepsilon$ may be below $-2/\varepsilon$.
*Repair:* there the integrand is at most $C2^{-1/\varepsilon}$, and $|M|\le C2^{-1/\varepsilon}(\varepsilon N(1)+1/\varepsilon)\le R\varepsilon$.

**5. Last generation.** The draft's bisection stops at length about $T^{-2}$ even if the energy still exceeds one. Corollary 4 does not apply to those leaves.
*Repair:* there $S\le N(\text{leaf})$, with bounded moments, and $T\int_{\text{leaf}}\rho_a\le CTb/a$. The total is $O(T^{3/2})$ in expectation for fixed $a$.

**6. Wording.**

* Section 2, $f'<0$: a jump just left of the first zero would force an *earlier* zero. "Prevent this one" is unclear.
* Lemma 2: the density bound $r$ holds if $r$ is measured from the right end of the window. From the left it is $1-r$. The common mass is at least $1/2$ either way.
* Section 7, general $f$: on the event with a bin wider than $\omega_0$, say that $E_3\le S$ and that $S/T^2$ is uniformly integrable. Take $\omega_0\to0$ before $c\to0$, since the smallness of $\omega_0$ depends on $c$.

## What I rederived

**Section 2.**

* Coordinates, $nL=\int f(u')^2dt$, $X'=-(1/\varepsilon+u')$, and $z=-X_-/T^2$.
* $m\le S$. Just before each right end $X>0$, and $X_-\le0$ at the first observation. Empty bins do not enter.
  Knots at observations follow by approximation: $m$ stays fixed, $u$ converges uniformly, and $-\varepsilon\le X_-\le0$ is closed.
  Zeros of $f'$ play no role here.
* The split formula $-(2z\Delta-z^2w/(ab))$, and $|\Delta|\ge cw/2$ when $|f'|\ge c$ on the bin.
* At most one robust crossing per good bin. With $\kappa_0=c\beta^2/(16C_0^2)$ one gets $|z|/(ab)\le c/2$ and
  gain $\ge\tfrac c2|z|w\ge\frac{c\,\kappa_0\beta}{2C_0}n^{-3}$, for both signs of $f'$. An observation exactly at the new knot is excluded by the same zero argument.
* A grid point exists once $G\ge C\beta^{-2}n^2$. For fixed $c,\beta$ the tolerance $\eta_n\to0$ is eventually small enough.
* $E_2=O(nL)$, and $S\le m+E_1+E_2+E_3$.
* The remark $m=S$. The value function in the position of one knot is strictly convex with derivative $(H_1-H_2)(2f-H_1-H_2)$,
  so equal heights occur for at most one position. The remark is correct, and unused.

**Lemma 1.**

* Active cells lie in the tube of radius $R(1+j)(b+\sqrt w)$, including the term $\varepsilon\le b$. Both geometric means are right:
  $\min(w/a^2,Bb/w)\le\sqrt{Bb}/a$ for $w\le b^2$, and $\min(w/a^2,B/\sqrt w)\le B^{2/3}a^{-2/3}$ for $w>b^2$.
* All four terms of the increment bound. After summation they are at most $b^{1/4}$, $b^{1/6}$, $\varepsilon b^{-1/2}\le\sqrt\varepsilon$ and $\varepsilon b^{-2/3}\le\varepsilon^{1/3}$, up to logarithms. So $1/7<1/6$ is safe.
* The curve is chosen after seeing the path, but the lists are deterministic and enumerated first. Entropy, variance levels and the random tube constant enter as in the audit.
* Using cells shorter than $\varepsilon^2$ is legitimate, because the oscillation bound keeps its $\varepsilon$ term.

**Lemma 2 and Proposition 3.**

* The equation, vanishing on $[1,\infty)$, $\Phi(x)=\int_x^{x+1}\Phi$ for $x\le-2$, and exponential decay.
  From distance $\theta$ below a window, the overshoot density at distance $s$ from its left end is
  $e^\theta$ if $\theta\le1-s$ and $e^\theta(1-e^{-(1-s)})$ otherwise. It is at least $1-s$.
* $\mathcal G(x_+)=k(x/\varepsilon)/(2\varepsilon)$ and $2\mathcal G\phi_a=\rho_a+O(\varepsilon a^{-2})$. The $k$ terms cancel exactly, so the normalization between jump count and tube mass is exactly $c_0$.
* The identity holds for Lipschitz $\psi$ even where $X'=0$. Support and Lipschitz constants of the telescoping pieces are as claimed.
  Different scales have different $R$. This is fine by Minkowski's inequality in $L^p$.

**Theorem 2.**

* Scaling of leaves: jump size $1/(T\sqrt b)$, width $a/\sqrt b$, and $\int_{\text{leaf}}\rho_a(X)dt=\sqrt b\int_0^1\rho_{a/\sqrt b}(\widetilde X)$.
* Hölder sum $CT^22^{-j/4}\min(1,(a2^{j/2})^{1/14})$, with total $Ca^{1/14}$. The $\beta^{-1}\varepsilon^{1/7}$ term is $O_\beta(T^{-1/7})$ after summation.
* De-Poissonization needs only blocks of length at most $T/2$. Uniform integrability and the $\delta^{1/4}$ bound follow from the same sum.

**Section 7 and the interface.**

* $\gamma=f'/f^2$, $V_\gamma\to V_1$, $\mathbb E\rho_a(\gamma^{-1/3}X)=\gamma^{1/3}\omega(a\gamma^{1/3})$ and $\int\gamma^{1/3}dv=I(f)$.
* $f_0=1/(\alpha+x)$ is in $\mathcal F$ with $|\gamma|=1$ and $I(f_0)=1$.
* Existence of $\kappa$. $\mathbb ES/T^2$ does not involve $a$, so $\limsup-\liminf\le Ca^{1/14}$ for every $a$. The limits are taken in the right order, $n\to\infty$ at fixed $a$, then $a\to0$. There is no circularity.
* Universality. $\omega$ is one function, and $\gamma$ is bounded, so $|\lambda_a(f)-\kappa I(f)|\le C_fa^{1/14}$.
* Selection. Near-minimizers with rational knots have the same counts, after doubling $\eta_n$, and form a countable family. So measurable near-extremal choices exist and Proposition 6 applies to them.
* Part 2. $\mathbb E(L-L^*)=o(n^{-2/3})$ gives uniformly integrable $nL/T$ and is exactly the hypothesis of Proposition 6.
* The symmetry of $\rho$ is needed to combine $\gamma>0$ and $\gamma<0$, and it is assumed.
* $\kappa>0$ from the draft's lower bound for the linear density, since that density is in $\mathcal F$.

## Numerical checks

Independent scripts, one thread.

* Split formula for three densities (increasing and decreasing): relative error below $10^{-13}$. $m\le S$: no violation in 6000 random partitions with knots at observations and empty bins.
* $\Phi$: $\sup|\Phi'|$ over unit windows falls from about $1$ to below $10^{-2}$ in five windows for the indicator and two rough random $g_0$, then reaches the discretization floor.
* Near-minimizers from dynamic programming with repeated insertion of profitable knots. They are not certified optimal, so $m$ is slightly below $S$.
  Means divided by $I(f)n^{2/3}$, with standard errors of about $0.03$ for $n\le3000$ and $0.05$ for $n=10000$:

| Density | $n$ | samples | $m$ | $S$ | tube, $a=0.25$ | tube, $a=0.05$ |
|---|---:|---:|---:|---:|---:|---:|
| $1/2+x$ | 300 | 100 | 0.873 | 0.876 | 0.712 | 0.742 |
| $1/2+x$ | 1000 | 40 | 0.741 | 0.759 | 0.655 | 0.664 |
| $1/2+x$ | 3000 | 20 | 0.676 | 0.706 | 0.656 | 0.635 |
| $1/2+x$ | 10000 | 8 | 0.724 | 0.797 | 0.700 | 0.738 |
| $1/(0.6+x)$ | 300 | 60 | 0.808 | 0.808 | 0.669 | 0.689 |
| $1/(0.6+x)$ | 1000 | 40 | 0.718 | 0.730 | 0.635 | 0.636 |
| $1/(0.6+x)$ | 3000 | 20 | 0.697 | 0.728 | 0.659 | 0.651 |

  The two densities agree within noise. These samples are too few to estimate $\kappa$.

* **A test that could have refuted Proposition 3.** It says that $X_-/\varepsilon$ is asymptotically uniform on $[-1,0]$ over the jumps in $S$.
  Yet many optimal knots sit exactly at observations, where $X_-/\varepsilon\in\{-1,0\}$. So the share of such jumps must tend to zero.
  For the linear density:

| $n$ | 100 | 300 | 1000 | 3000 | 10000 |
|---|---:|---:|---:|---:|---:|
| Share of jumps in $S$ with $X_-/\varepsilon\in\{-1,0\}$ | 0.242 | 0.215 | 0.169 | 0.149 | 0.096 |

  The decline fits the proposition. It is slow. A scaling heuristic (moving $u$ by $\varepsilon$ in $h^{-1/2}$ cells of length $h$ costs $\varepsilon^2h^{-3/2}$) suggests $\varepsilon^{1/3}=n^{-1/9}$.
  This is worth a remark in the text, since the quarter reported in section 9 looks like a contradiction at first.

## Taken on trust

* Theorem 3, Proposition 6, Corollary 7.
* The draft's tube lemma, fourth moments under conditioning, and lower bound $m\ge cn^{2/3}$ for the linear density. I read their written proofs for hypotheses and normalization, and found the uses consistent. I did not referee them again or check the Lean files.

## Summary

Correct after minor repairs, conditional on sections 4 to 6. The only repair that changes a construction is the comparator near jumps of $f$ (issue 1).
The statement about grids should say where the supremum over $G$ stands (issue 2). The rest is a line each.

## Second pass

Recheck of the repaired text, sections 1, 3, 7 and 10 only, plus the use of the new case (ii) of Proposition 6.
The proof of Proposition 6 is left to the other referee.

**Verdict: all repairs are correct. Nothing remains open in my part.**

| Item | Verdict |
|---|---|
| Comparator | Correct |
| Supremum over $G$ inside the expectation | Correct |
| Last-generation leaves | Correct |
| Tail of $\Phi$ | Correct |
| Corollary 4 for large $\varepsilon$ | Correct |
| Order of limits in section 7 | Correct |
| Section 10, the statement claimed as proved | Correct |

**Comparator.** Rederived. $n(P_n(I)-P(I))=T\Delta Z$ gives $n(P_n(I)-P(I))^2/w=(\Delta Z)^2/(Tw)$, and $w\ge c/T$ makes this at most $C(\Delta Z)^2$.
The bias is at most $C$ per bin plus $Cn/G\le Cn^{1/3}/c_G$ per breakpoint, since $\bar f_I$ is the best constant. The snapped ends of a bin stay in one fixed window of bounded
$t$-length, so the oscillation there serves all $G$ at once. Its fourth moment gives $\|\mathcal E\|_{L^2}\le CT$ by Minkowski. The argument needs $n$ large, which is enough.
For $L\le L^*+n^{-1}$ one unit is added to $nL$. The mixed case ($L^2$-bounded plus $L^1$-null) is uniformly integrable.

**Supremum over $G$.** Pairs $(G,H)$ are countable, because each grid has finitely many partitions, so a measurable near-extremal pair exists. It satisfies case (ii) of Proposition 6
with random $G$, and the comparator gives Theorem 2 its common $\mathcal E$. The crossing bound needs $D_n\ge C(c,C_0)\beta^{-2}$, which holds eventually at fixed $c,\beta$, for all $G$ at once.
I also followed the grid step in Proposition 6. The mesh bound is deterministic and the contradiction is samplewise, so the choice of $G$ is indeed irrelevant there.

**Last leaves.** At most $\mathcal E$ disjoint leaves have energy above one. Hölder gives $(T^3)^{1/4}T^{3/4}=T^{3/2}$ for $S$, and the tube term is at most $\mathcal E\cdot C/(Ta)$, so $C/a$ in expectation.

**Tail of $\Phi$ and Corollary 4.** $2^{-1/\varepsilon}/\varepsilon\le C\varepsilon$, so the remainder is at most $R\varepsilon$. For $\varepsilon>2^{-14}$ and $a\ge\varepsilon$ one has $a^{1/14}>\frac12$, and both quantities are at most $CQ$.

**Order of limits.** At fixed $c,\beta,\omega_0$ let $n\to\infty$. The wide-bin event has probability $O(T/(c(\omega_0)n))$, and $E_3\le S$ is uniformly integrable. Then $\beta\to0$ removes $E_1$,
$\omega_0\to0$ at fixed $c$ is allowed, and $\delta(c)\to0$ last.

**Section 10.** If the observation at a knot is counted to the right, $X_-=0$. If it is counted to the left, $X=0$ after the jump, so $X_-=-\varepsilon$.
The number $B$ of such jumps does not depend on $\beta$ and satisfies $B\le E_1$ for every $\beta>0$. Theorem 2 gives $\limsup\mathbb EB/T^2\le C\beta$ for all $\beta$, hence $\mathbb EB/T^2\to0$.
Since $S\ge m$ and $m/T^2\to\kappa I(f)>0$ in probability, $B/S\to0$ in probability. This includes limiting minimizers, where $S\ge m$ is the bound to use.
As $m\le S$ and $m$ has the same limit, the share among knots vanishes as well. The heuristic is labelled as such, and the arithmetic $h=\varepsilon^{4/3}$ is right.

**Numerical.** I reran the share of jumps at observations on the same samples with 70 instead of 22 solver rounds. It changed from $0.159$ to $0.157$ at $n=3000$ (12 samples)
and from $0.091$ to $0.094$ at $n=10000$ (3 samples), while $S-m$ shrank. So the decline in the table is not an artefact of incomplete optimization.
The repaired comparator, maximized over 40 grid sizes $G\ge T^2$ for one density with a jump, has mean $nL/T$ of $1.07$, $1.34$ and $1.08$ at $n=300$, $3000$ and $30000$ (30 samples each).
The old one behaved equally well on this density, so this only shows that the new bound is stable. It does not exhibit the old problem.

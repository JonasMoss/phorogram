# Referee report: fixed-bin Notes I to V

Written by an AI agent acting as referee. No human has read it. Commit reviewed: `2753090c`.

Notes: [I](../note/fixed-bin/histogram-curvature.tex), [II](../note/fixed-bin/histogram-margin-rates.tex), [III](../note/fixed-bin/histogram-two-scale-limit.tex), [IV](../note/fixed-bin/histogram-multiscale.tex), [V](../note/fixed-bin/histogram-universality.tex). Page numbers are those of the notes.

## Verdict

I found no wrong theorem and no gap that I could not fill. The main statements of I, III, IV and V may be cited as stated, with the fitting rule and hypotheses given in each note. Theorem 1 of II is correct if "$b_n\downarrow0$" means **nonincreasing** to zero; if it only means $b_n\to0$ the theorem is false (finding 1), so the book must say it. The coupling results in IV and V rest on the Komlós, Major and Tusnády (KMT) theorem; I, II and III do not need it. The status stays **Paper**, refereed by an AI agent.

## Main statements

| Statement | Verdict |
|---|---|
| I, p. 1: positive widths, distinct positive heights, gradient, Hessian $V$, full rank of $J$ | correct |
| I, Theorem 1: unique optimum with $V\succ0$ for almost every $\theta$ | correct |
| I, p. 3: open and dense in $C^1$ among positive densities | correct |
| I, Theorem 2: no curvature at the optimum for a residual set in $H^1$ | correct |
| I, p. 4: joint cube-root law, Gaussian choice among ties | correct |
| I, Theorem 3: error not tight at rate $n^{-1/3}$ on a residual set | correct |
| II, Theorem 1: test of a proposed rate | correct for nonincreasing $b_n$ |
| II, Theorem 2: a sharp scale exists exactly when $R_n/R_{2n}$ is bounded | correct |
| II, pp. 4 to 6: conditional rates, condition on $\omega$, heights, examples | correct |
| III: limit at the critical size, joint limit, heights | correct |
| IV, Theorem 1: $(\hat t_n-s)/H_n\to1$ | correct, given KMT |
| IV, Theorem 2: bridge coupling with error $O_p((\log n)^3/n)$ | correct, given KMT |
| IV, p. 4: one scale, and separated scales with coverage | correct |
| IV, Theorem 3, Corollary p. 8, extension to fixed $k$, Theorem 4 | correct, given KMT |
| V: every law on $[1,2]$, both constructions | correct, given KMT |

## Findings

No finding is serious for the results. The first changes a hypothesis as a reader might read it.

**1. Monotonicity is needed (II, Theorem 1, p. 1; used on p. 3, "The upper bound by shells").** The proof uses $b_m/b_n\le C(n/m)^q$ for all $m\le n$, and $u>Kb_n\Rightarrow m<n$. Both need $b_n$ to be nonincreasing. Boundedness of $b_n/b_{2n}$ only links $n$ to $2n$, so it says nothing across different odd parts.

Counterexample without monotonicity: take the smooth density on II, p. 6, where $R_{n_j}\ge a_j$ and $R_{4n_j}\le 2a_{j+1}=2a_j^2$. Let $n'_j=4n_j+1$, which is odd. Put $b_{n'_j}=R_{n'_j}$ and $b_{2m}=\max(b_m/2,R_{2m})$ along $n'_j,2n'_j,4n'_j,\ldots$. At all other $n$ put $b_n=\max_{m\le n}(m/n)R_m$. Then $b_n\to0$, $b_n/b_{2n}\le2$ and $R_n\le b_n$. But (4) with $a=1/5$ gives $D_{n'_j}\ge c\,a_j$ with probability bounded below, while $b_{n'_j}\le2a_j^2$. So $D_n\ne O_p(b_n)$.

*Repair:* write "for every positive nonincreasing sequence $b_n\to0$". Theorem 2 is unaffected, since it applies Theorem 1 only to $b_n=R_n$, which is nonincreasing.

**2. Tie-breaking and the winner (I, p. 4).** $T_n$ is "nearest to $\hat t_n$" with no rule for equal distances. *Repair:* fix any deterministic rule; the probability of equal distances tends to zero. It would also help to state in the result that $T$ is independent of the family $(U_t)_t$, which the proof gives, and that every optimum wins with positive probability, which is proved only on II, p. 3. A reader who conditions on $T=t$ needs the second fact.

**3. The remainder in the shell sums (II, p. 3).** The text says the uniform remainder and the optimization gap are negligible "already at the first radius". The reason is missing. *Repair:* the displayed bound gives $\omega(u)\ge c\sqrt{u/n}$ at $u=AKb_n$, and $\omega$ is nondecreasing, so $n^{-1}$ and $o_p(n^{-3/4})$ are $o_p(\omega(u))$ for all larger $u$, because $\sqrt n\,b_n\to\infty$.

**4. What IV proves for $k>2$ (IV, p. 8).** Only the bridge coupling with absolute error is extended to fixed $k$. The relative approximation of Theorem 1 and the rule on p. 4 are proved for two bins. The relative version for general $k$ is in the [README](../note/fixed-bin/README.md#relative-accuracy-on-all-scales), not in IV. The book should cite the right place.

**5. Two steps on IV, p. 8 are very short.** I checked both. (a) If every cut of one partition is within $2r$ of some cut of another, then for small $r$ the matching is one-to-one and preserves order, because the cuts are separated by a fixed distance. So the partitions are within $2r$ of each other, which proves the claim about $3r$. (b) The comparison $Y_I$ is no longer linear in $Z$. It is strictly increasing with slope at least $c\sqrt r$, so $0\le Y_I\le\epsilon$ confines $Z$ to an interval of length at most $\epsilon/(c\sqrt r)$, and the two-bin tail bound applies.

**6. The earlier review of Note VI is not on file.** The README says an AI agent refereed VI and the section on finite ties. The commit recording this (`96493951`) changes only the README and three index files, and I found no such report in this directory. I could not check what that review covered.

## How the main steps were checked

**I, p. 1.** I derived the gradient and Hessian by hand. At a stationary point $D_j\,\partial_l m_j=-(J^\top\operatorname{diag}(w_i\phi''(a_i))J)_{jl}$, which gives the boxed formula for both losses. A numerical check with $k=3$ at 200 random stationary points per loss agreed to relative error about $10^{-6}$.

**I, Theorem 1.** The interpolation has $2d$ conditions and $2d$ unknowns. A kernel element would have $2d+2$ zeros and degree at most $2d+1$. The change of variable $s$ makes the parameter map Lipschitz, and $s$ sends null sets to null sets. Hence both exceptional images are null. With $k=3$ I also found numerically that $\det D\Theta$ is $\pm\det V/\prod_j D_j$ times a nonzero interpolation determinant, so the singular points of the map are exactly the degenerate stationary points. The uniqueness argument through differentiability of the optimal value is sound.

**I, Theorems 2 and 3.** The local change of $G$ has $H^1$ size $O(|c|\sqrt\rho)$, keeps heights and densities at the cuts, and shifts $V$ by exactly $cI$. The remainder is cubic uniformly in small $\rho$. The openness arguments work because $\mathcal T$ is upper semicontinuous and, for fixed $n$, the sample law is continuous in total variation. Constant densities fail the conditions, but this does no harm to density of the sets.

**I, p. 4.** Assumptions: $f\in H^1$ is nonconstant and may vanish in places. At *every* optimum, $f$ is differentiable at the cuts and $V\succ0$. Widths are at least $\delta_n$ with $\sqrt n\,\delta_n\to\infty$, and the fitting gap is $o_p(n^{-2/3})$. These suffice for consistency, finiteness of $\mathcal T$, the shell bound, tightness of the local process and the argmax step. The variance $D_j^2f(t_j)|u_j|$, the drift $-u^\top Vu/2$ and the cross-covariance $O(n^{-1/6})$ are right.

Simulation for $f(x)=2x$, searching a local grid around the known optimum:

| Loss, $k$ | $n$ | Sample | Limit |
|---|---|---|---|
| $L^2$, 2 | $2\cdot10^5$ | variance 0.660 | 0.637 |
| KL, 2 | $2\cdot10^5$ | variance 0.663 | 0.676 |
| $L^2$, 3 | $10^{11}$ | variances 0.972, 1.292; covariance 0.837 | 0.963, 1.308; 0.846 |

The differences are within Monte Carlo error (3000 runs for $k=2$, 8000 for $k=3$). For $k=3$ at $n=2\cdot10^5$ the sample values are 4 to 7 percent below the limit.

**II.** I rederived the attainment of $R_n$, the bounds (2) and (3), positivity of each selection probability, the lower bound (4), necessity of doubling, the bound using several separated radii on p. 4, and the equivalence with $\psi(Lr)\ge2\psi(r)$. Both examples on p. 6 hold, including the plateau where $\hat t_n$ lies in the optimal set with probability tending to one.

**III.** The balance $n_j\approx16r_j/(c^2b_j^2)$, the choice of $j(n)$, all three ranges of $\tau$, the value $0.4661$ and the height slopes $2c$ are right.

**IV.** With $\epsilon=C_0\log n/\sqrt n$ and $r=A_0(\log n)^3/n$, estimate (1) is of order $C_0/\sqrt{A_0}$, as needed. The powers $5/8$ and $1/8$ on p. 3 are right. In the rule for several scales, zero must maximize every earlier score and cannot maximize the selected one, which gives the first positive gain. The two examples on p. 5 have the same margin at every radius and the stated limits. On p. 7 the crossing rate per side is $z\varphi(z)/2$. A numerical eigenvalue for the killed Ornstein-Uhlenbeck process divided by this is 0.873, 0.926, 0.956 and 0.972 at $z=3,4,5,6$, consistent with a limit of one. In Theorem 4 the pieces of $A$ match, the estimates keep other stages from interfering, and $c$ can be chosen last.

**V.** I checked the common setup on pp. 1 to 3. The finite-law proof on pp. 4 and 5 I read more quickly, as the task asked, and found it correct, including the table. In the second construction (pp. 6 and 7) the profile is strictly increasing and flat at zero. The error in (1) divided by $\sqrt{|h|}$ is $o_p(z^{-2})$ on the whole range used. The gain factor $e^{\epsilon L/2}$ dominates $z^2=O(\log L)$. This is the construction in Theorem 4 of IV, so the book needs only one of them.

## Dependencies

* **KMT coupling.** Used in IV and V. A classical theorem, and also in Lean here as [`exists_density_kmt`](../lean/Penalised/EmpiricalKMT.lean). I read that statement, not its proof. It gives the bound uniformly over $[0,1]$ for the project's `H1Density` class.
* **Kim and Pollard (1990), Lemma 2.6.** Uniqueness of a Gaussian argmax. Used in I. I know the statement but did not open the paper.
* **Standard tools**, not rechecked: the area formula, Rademacher's theorem, Baire's theorem, the argmax theorem, and maximal inequalities for random signs.
* None of the five notes uses VI or an unrefereed note as an input. Some arguments repeat across notes, but each note gives its own.

## What I did not check

* Note VI, the README's own proofs, and the Lean files, apart from the KMT statement.
* The literature comparison and whether any result is new.
* That each PDF matches its TeX source. I reviewed the TeX.
* The very large sample sizes in III, IV and V cannot be simulated. Those results rest on the written proofs only.
* The simulations search near the known optimum, so they do not test consistency or the choice among several optima.

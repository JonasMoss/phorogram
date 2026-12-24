# Referee report on `uneven-menus.md`

*Written by an AI agent (Claude), not the author of the note. No human has checked it.* I read [uneven-menus.md](../notes/uneven-menus.md) completely and looked for an error in every step.

## 1. Verdict

**Theorem 1 and Corollaries 2, 3 and 4 are correct, given the quoted results.** I found no error. I found no gap that needs a new idea. Two places are stated more generally than what the source gives (points 1 and 2). One quotation is weaker than what is used, but the missing part is in Lean under another name (point 3). The rest is wording. All repairs are one or two lines.

The dangerous step is Lemma 2, that the slope of the limit does not depend on the menu. It holds, and the Lean statement `slopes_agree` is strong enough for it.

## 2. Points

**1. Gap, small. Lemma 2 is claimed for too many sequences.** *Place:* section 3 (set-up) and Lemma 2. *Reason:* section 3 allows $K$ to be any measurable function of the increments of $W$ on $[0,\ell]$. In `slopes_agree` the partitions are functions of $g$, and $g$ is the sequence of the increments on the mesh $\delta\mathbb Z$ only. A partition that also looks at $W$ between the mesh points is not covered. *Repair:* say in section 3 that $K$ is a function of the increments of $W$ on its mesh $\delta\mathbb Z$. This is true for every chain that the note uses: the optimal chain in $t^j\subset2^{-n_j}\mathbb Z$ and the plain optimal chain on a mesh. Being a function of the coarser mesh, it is also a function of the finer one. So no conclusion changes. (Q2) in section 2 should say the same.

**2. Minor. The bound $A=C+2$ in Lemma 2.** The mean cost of $\pi$ is at most $(e(\hat K_j)+\frac x4)\Lambda$. (Q2) does not say that $x$ is small, so $\frac x4\le1$ is not known. *Repair:* replace $x$ by $\min(x,1)$. The property stays true for a smaller $x$.

**3. Minor. Corollary 3 quotes `menu_score_attains` for more than it says.** That theorem is about the number `placedConst`, that is $\int(f|f'|)^{2/3}\varphi(\lambda\rho/\theta_f)$. It says $\sqrt\lambda(\texttt{placedConst}-O)\to cJ^{3/2}$. It does not say that the risk of the histograms converges to this number. *Repair:* quote also `placed_risk` in `GridGeneral/PlacedLimit.lean`, for fixed $\lambda$ and $n\to\infty$. Its hypotheses hold, since the density is at least $\lambda^{-1/2}$. It takes $G$ cells and has $G+1$ knots, so use $G=\lfloor\lambda T\rfloor-1$. Then $G/T\to\lambda$ and there are at most $\lambda T$ knots.

**4. Minor. (Q1) contains two facts that are not in the two Lean theorems it names.** $\mathbb E\inf F\ge C\ell$ over all partitions with real knots, and that $\varphi$ of the note is the Lean $\varphi$. In Lean $C$ is `sharpC`, an infimum over meshes, and `best_mean_ge` is the bound on a mesh. *Repair:* cite [score-knots.md](../notes/score-knots.md), 2.2: add points, use continuity of the path, and let the mesh tend to zero. The Lean `phi r` is `gridC 1 1 (1/r)`, the infimum over $m$ of the mean cost of $m$ equal cells per unit length. So $\varphi_*\le\varphi$ is exact.

**5. Minor. "Round $\ell_j$ up" in section 7.** It reads as if $\ell_j$ is rounded up to an integer. This is not a small change if $\ell_j$ is small. *Repair:* round $\ell_j$ up to a dyadic number, very close to $\ell_j$, and then repeat the pattern until the length is an integer. The number of cells stays at most $r_j$ per unit length, since the length only grows.

**6. Minor. The word "disjoint" in (3.1).** In section 7 the intervals $(p-\zeta,p+\zeta)$ are disjoint, but two replaced clusters can share a bin. So the gains do not add up only because the places are disjoint. They add up because the replacements are made one after the other, and each one lowers the current cost by the bound of Lemma 6. The note says this later ("one after the other"). *Repair:* say in (3.1) "at disjoint places, or one after the other with the stated gain each time". I checked the claim that a neighbour moves by less than $\zeta$. Let $p'<p$ be tame. Its cluster lies below $p-\zeta$. If $A$ is not in this cluster, the whole cluster is to the left of $A$, and $A$ stays. If $A$ is in it, the new neighbour is $p'$, and $|A-p'|<\zeta$. Also $|p-p'|>2\zeta$, so $p'$ is not in the interval of $p$.

**7. Minor. Lemma 1(c), the ends of the blocks.** The kink at the end of a block has no bound. So $\mathbb E|d\hat c_j'|((0,1))\le1$ is not proved, and need not hold. What holds is this bound on the event that $(-R,R)$ contains no end of a block. The probability of this event tends to $1$. Then Fatou's lemma and lower semicontinuity give $\mathbb E|dc'|((0,1))\le1$ for the limit. One sentence is enough.

**8. Minor. Lemma 3(ii), the pair of cells at the end of a block.** (Q3) sums over the $\lfloor m/H\rfloor-1$ inner pairs of one block. The stationary mean has one more pair per block. It is not negative, so the inequality $\beta_L-\varepsilon\le\dots$ is right. (Q3) also needs an even number of mesh cells, which holds for $\ell_j\in\mathbb N$ and $\delta_j=2^{-j}$, $j\ge1$.

**9. Minor. The table of limits.** (7.1) needs $\theta<\varepsilon$. So $\zeta'<\varepsilon$ has to be fixed at the start, and $\zeta$ has to be small in terms of $b$. The table is consistent with this: $b$ is fixed while $\zeta\to0$, and $\zeta'$ is fixed while $b\to0$.

## 3. The quoted statements, checked at source

| Quoted | What the source says | Enough? |
|---|---|---|
| (Q2) `slopes_agree` | For all $\vartheta>0$, $0<r_1\le1$, $A>0$ there are $x,\delta_0,L$ *before* $\delta,m,H,\pi,\pi'$. $\frac{r_1}2\le H\delta\le r_1$, $L\le\delta m$. Both partitions contain $0$ and $m$, are measurable functions of the mesh increments, and have integrable cost, mean cost at most $A\delta m$ and mean excess at most $x\delta m$ over the best chain on the same mesh. No optimality and no penalty. The cost is $\frac{L^3}{12}+\frac{(\Delta W)^2}L$. The sum of $\lvert m_k-m_k'\rvert$ is at most $\vartheta\delta m$. | Yes, with points 1 and 2 |
| (Q3) `plain_cells` | $\varepsilon$, then $r_0$, then every $r_1\le r_0$, then $x,\delta_0$, then $\delta$, then $L(\delta)$, then every nearly optimal partition of an even number of cells. Two-sided bound for the variation per unit length against `kinkLim`. No penalty on the chain. | Yes, more than needed |
| `kinkLim`, `lawC_eq_zeta` | `kinkLim` is the limit in the order length, mesh, penalty. $\texttt{lawC}=2\cdot\frac{-\zeta(1/2)}{\sqrt{2\pi}}\cdot\texttt{kinkLim}$. | Yes |
| `phi_limit` | $\sqrt r(\varphi(r)-C)\to\texttt{lawC}$ for real $r\to\infty$. | Yes |
| (Q4) equal-spacing.md, Theorem 2 | Every periodic set with $n$ points per period and any real period, also with points counted twice. $D(P)$ is the mean of $\psi_P$ over a period (its section 3). No error term. | Yes |
| (Q5) Lemma 10 | Almost surely for all $p$ and all constants at once. | Yes |
| (Q6) Lemma 11 | The proof uses (5.1), which is (b) here, the one-sided limits of $c'$, and Lemma 10. It uses no uniqueness and no optimality of a mesh chain. | Yes |
| score-knots.md, Theorem 2 | Deterministic sets that may change with $n$ in any way, at most $(\lambda+o(1))T$ points, $f\in H^1$, zeros of $f$ and $f'$ allowed. | Yes |

The statements in the project files contain no `sorry` and the project declares no axiom (text search). I did not compile anything.

## 4. The steps I tried to break

* **Two independent phases.** $\hat K_j$ and $\hat K'_{j'}$ use the same $W$. For fixed $\tau,\tau'$ both restricted partitions are functions of the path on the finer mesh. $x,\delta_0,L$ do not depend on the mesh, the lengths, the menus or the phases. The mean over $\tau,\tau'$ comes after (Q2). Given $W$ the two slopes are independent, and Jensen's inequality is used at finite $j,j'$. So the limit is a function of $W$, the same for all menus. No limit of a product is taken.
* **The menu cannot choose the kinks.** Only the limiting slope enters $\mathcal K$ and $h_p$. $h_p$ does not depend on $r$ or on the menu. The optimal chain enters only through "tame", and the number of kinks that are not tame is bounded in the mean and multiplied by $T/\varepsilon$, both fixed before $b,\zeta$.
* **$\beta\ge\beta_L$.** Correct. The tent functions add up to at most $1$. The part of $ds_0$ on the accumulation points of $K$ is zero by the bound $\lvert ds_0\rvert((a,b))\le b-a$ and Lemma 3(i). So nothing of `kinkLim` can be lost in small kinks.
* **Decoupling.** Lemma 4 is right. In Lemma 5 the measure $\mathfrak m$ does not depend on the place, by invariance under dyadic shifts, and the convergence is in total variation. So $\Phi$ may depend on $\tau$, on $p$, on $j$ and on the menu. This is why gaps and clusters do no harm.
* **Average over the menu.** $p+\tau$ is uniform modulo $\ell_j$, exactly. $\bar M_j$ has gaps at most $G$ and at most $N_j(1+\frac1G+\frac1{N_j})$ points per period. The added points only lower $a_p$. No window is used.
* **Clusters.** Lemma 6 allows any number of knots anywhere in $(p-\zeta,p+\zeta)$, also when $p$ is one of them. I derived the two square terms and the term $\frac{(y-y')^2}{2d}$ again.
* **Is the new object a free partition?** Yes. $A\le p-\zeta<p<p+\zeta\le B$, and later neighbours are still at distance at least $\frac b2$. The bins have positive length. The rule may use the whole path, since $F\ge\inf F$ holds for each path.
* **Constants in (7.2).** $\mathbb EY^2\le\frac32G$, $\mathbb E(Y-T)^+\le\frac{3G}{2T}$, the far term $\frac{4T^2}{\varepsilon\pi\zeta}\sqrt{\frac2{\pi H}}$ and (5.1) are right. The order of the limits is consistent.
* **Passage to the limit for tame kinks.** The remark on $(g(W),W,Y_j)$ is true for every measurable $g$. $p$ is isolated in the limit set $K$, so the last knot before $p-\zeta$ tends to $p^-$. The dependence on the subsequence does no harm, because the subsequence is fixed first.
* **Corollary 2.** Correct. The tangent argument gives a positive constant for $\lvert g_i-1\rvert>\eta$, also for very long gaps. The added points spoil at most $\frac{N_j}G+1$ gaps.
* **Corollary 3.** $(f|f'|)^{2/3}\theta_f^{1/2}=f^{1/2}|f'|$, Hölder's inequality, and the bound with $M$ for all $r>0$ are right ($M=r_0$ works). Where $f'=0$ the integrand of $R_*$ is zero. The set $\{f=0\}$ adds nothing, since $f'=0$ almost everywhere on it. The menus may depend on $n$.
* **Corollary 4.** Correct, not circular: $c\ge2\gamma\beta\ge2\gamma\beta_L=c$.

## 5. Numerical checks (own code, not in the repository)

* *Lemma 6.* $200000$ random cases, half of the points with the least height that the condition allows. No failure, with the explicit remainder and with the stated form $K_b\zeta^{0.4}$.
* *(Q4).* Monte Carlo for the mean of $\psi_P$, standard errors in brackets:

| Pattern | Mean gap | Mean of $\psi_P$ | $\gamma\sqrt{\bar g}$ |
|---|--:|--:|--:|
| equal | 1 | 0.583 (0.003) | 0.583 |
| 1.2, 0.8 | 1 | 0.597 (0.003) | 0.583 |
| three gaps 0.02, one 3.94 | 1 | 1.072 (0.007) | 0.583 |
| eight gaps 0.5, one 5 | 1 | 0.781 (0.006) | 0.583 |
| 13 gaps 0.7, 7 gaps 1.3, one 1.8 | 0.952 | 0.600 (0.004) | 0.569 |

* *Lemma 2.* Eight paths of length $16$, mesh $\frac1{2048}$. The entry is $\sum_k\lvert m_k-m_k'\rvert$ per unit length, cells of length $\frac14$, between the best chain in the menu and the best chain on the mesh. Standard errors are $0.01$ to $0.06$.

| Menu | $r=8$ | $r=32$ | $r=128$ | $r=512$ |
|---|--:|--:|--:|--:|
| equal | 0.55 | 0.33 | 0.19 | 0.10 |
| random points | 0.65 | 0.45 | 0.27 | 0.13 |
| clusters of four | 0.70 | 0.50 | 0.29 | 0.14 |
| density $1.8r$ and $0.2r$ in turn | 0.64 | 0.51 | 0.36 | 0.20 |

The differences fall for every menu, as Lemma 2 says. The mean cost of every uneven menu was above that of the equal one at each $r$. This does not test the constant $c$.

## 6. What I did not check

* The proofs in Lean. I read the statements and the definitions of the cost, `Part`, `cellSlope`, `cellDiff`, `cellVar`, `beta`, `kinkLim`, `sharpC`, `gridC`, `placedConst`.
* The proof of Theorem 2 of equal-spacing.md line by line. I read it and tested the result. It has its own referee.
* The proof of Theorem 2 of score-knots.md. I read it once and saw no error. It has its own referee.
* Denisov's theorem and the facts on meanders, which are standard.
* The author's scripts in `sim/uneven`. I read the outputs, and I recomputed the predicted value $0.073$, the entry $0.691$ and the formula for random points.

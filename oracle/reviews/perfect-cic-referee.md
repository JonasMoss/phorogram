# Referee reports on perfect AIC (CIC)

*Two AI agents, each working alone, reviewed the parts of the proof that had no referee, at commit e63d59ff. No human has read the proofs or these reports. The findings on wording and simulations have been acted on in the entry and the notes, so line numbers refer to that commit.*

## Referee report: count-optimism.md, section 6

Repository at commit e63d59ff. The referee is an AI agent. Lines refer to `oracle/notes/count-optimism.md` (N) and `oracle/entries/width-and-price.md` (E).

### Verdict

**The theorem and its proof are correct.** I found no mathematical gap in section 6. I redid every step below. The remarks are about wording, one missing definition in the entry, one entry sentence that is false at critical width, and the simulation.

| Claim | Hypotheses | Verdict |
|---|---|---|
| Main theorem, N566-588 | $f>0$ nonconstant $C^1$, $n^{1/3}w\to c\in(0,\infty)$, every $1\le k\le\lfloor1/w\rfloor$, common tolerance $o(1/(nw))$, exact optimism | Correct |
| Brownian version, N590 | $\theta\ne0$, $T\to\infty$, tolerance $o(T)$ | Correct |
| Path bounds (3), (4) | $\lvert q\rvert\le1/4$; the lower bound with $b_0$ needs $f$ nonconstant and $T$ large | Correct |
| Free minimum (5) | fixed real $p$, fixed $\lvert q\rvert\le1/4$ | Correct |
| Interior counts (6), loss | fixed $z\in(0,1)$, any maximiser $p_z$ | Correct |
| Endpoint | $k/T\to1$ | Correct |
| Uniform limit (1) | $k/T\ge\delta$, $\delta$ fixed | Correct |
| Selection | from (1) and (4) | Correct |
| Limiting correction, relative calibration, count location | as in the theorem | Correct |
| Almost sure version, N1015 | one Brownian path, integer $T$ | Correct |
| Larger widths, N1028 | $w\to0$, $n^{1/3}w\to\infty$, tolerance $o(w^2)$ | Correct |
| Flat case, N1059 | $f=1$, $n^{1/3}w\to c$ finite | Correct |
| E Theorem 3 part 1 | $w\to0$, $\liminf n^{1/3}w>0$ | Correct |
| E displayed limit, E279-280 | $kw\to z\in(0,1)$ | Correct once "a price for $z$" is defined |

### Points I tried to break

1. **Identities.** $S=B-N+2X$ and $D=B+N$ are exact. In (2) the remainder is $B[1/(1-q)-(1+q)]=q^2B/(1-q)$. The common reference gives $nO_n=E(D-S)$, so the optimism is centred correctly.
2. **Coupling.** The count error is $O(\log n/\sqrt{nw})\to0$, since $nw$ is at least of order $n^{2/3}$. The bridge term over length $M$ is $O(Mw\sqrt T)=O(M\sqrt w)$. All moments of $Z$ are bounded. Strict counts are left limits, and closed cells include the jumps.
3. **(3).** Refining to widths in $[1,2]$ costs at most $\sqrt{B\,N_{\rm ref}}$ in $X$. No lower bound on $\lvert f'\rvert$ is used. The constant $1/2$ works at both ends of $\lvert q\rvert\le1/4$ ($1/(1-q)\ge0.8$).
4. **(4).** The gap is $2N-2X$, so it is $\lesssim T(Z+(T/k)\sqrt Z)$. The bias bound uses one patch where $f'\ne0$ and Jensen over at most $k$ pieces. Zeros of $f'$ elsewhere do no harm.
5. **(5).** Orders: $T$, then $M$. The auxiliary cuts lie in $[t\mp3,t\mp1]$, so all widths stay at least one, and neighbourhoods are disjoint for $M\ge8$. Refinement lowers the unpriced part because $1-q>0$. Negative prices enter only through $\lvert p\rvert$ per unit length.
6. **Price scaling.** With noise variance $v$ and slope $a$, the local cost is $v$ times the unit cost with $\theta=a/\sqrt v$ and price $p/v$. Tilting preserves this.
7. **Interior counts.** $\epsilon,\eta$ are fixed first, then $M$, then the neighbourhood, then $T$. The reserve constant $C_{p,u}$ depends only on $p,z$, so there is no circularity. I recomputed the margins $\eta(1-z)$ and $\eta(z-1/u)=\eta z/2$, both bounds on $K_\pm$, and the cost of a mixture. Switching passes from above the upper limit to below it in steps of at most $M$, so it hits the interval.
8. **Non-unique price.** Any maximiser works. All choices give the same $s(z)$ by definition, and the same $d(z)$ because the actual $D_k/T$ converges to each candidate.
9. **Endpoint.** $(\ell+2)\min(\ell-1,1)\le4(\ell-1)$ holds. The order $M$, $\gamma$, $\delta'$ is right. Errors are summed over all blocks before good blocks are chosen, so there is no selection effect. $e(0)=s(1)$ and $e'(0)=d(1)$.
10. **Uniform integrability.** (4) dominates the supremum over $k\ge\delta T$ by $C_\delta(1+Z)$. In the selection step $T/k\ge1$, so the centred gap is at most $C(1+Z)b_k$, with all moments.
11. **$n^{1/3}w\to\infty$.** With $\lambda^2=nw^3$ the normalised gap is $O((1+Z)(T/k)/\lambda)$. Since $1/(nw)=o(w^2)$, the original tolerance suffices for the subsequence argument.
12. **Flat case.** The dyadic sum gives $\sum_h\sqrt{\delta/h}=O(\sqrt\delta)$. Three-cell windows and "one start per cell" are right.

### Lean citations

I read the statements and searched the listed files for `sorry`, `axiom` and `native_decide` (none). I did not build.

* `mean_limit_signed`, `brownian_deriv_signed`: all real $\theta,p$, including $\theta=0$, which the points with $f'=0$ need. They match the use.
* `support_interior`: matches section 5, for **one** $\theta$. Section 6 rightly argues again for the integrated $h$ (N770).
* `few_bad`, `extract`: match, with $m=M-2$ and tracking error $2\gamma$.
* `repair_bracket`, `complete_count`: match N540-553. Homogeneous case only, as N559 indicates.
* `exact_regret`, `Controls.localize`, `Controls.regret`, `full_regret`, `Row.oracle_limit`: match. The section supplies their hypotheses for all large $n$.

### Findings, by severity

1. **E286-287, false at critical width as worded.** "They only find the best ordinary price." At $z=1$ no finite price is involved (N921 says so), and the optimum can be there. In my simulation with $\theta=1$ and least width 1, every price tried from $-80$ to $9$ gave a loss above $d(1)=13/12$. For $f=\frac12+x$, $w=n^{-1/3}$ the table at N1096 also approaches $d(1)=1.083$. The sentence is fine for the small $\delta$ it goes on to discuss. *Repair:* "They only find the best ordinary price, or the largest number of bins, which is the limit of price $-\infty$." Likewise E277-278, "every number has a price", needs $0<z<1$.
2. **E279, undefined term.** "Let $p$ be a price for $z$" is not defined, and the Lean link at E282 gives prices for one slope only. *Repair:* "let $p\in\mathbb R$ maximise $h(p)-pz$", with $h$ linked to N603. Say that existence for varying $f$ is Paper. Also say that $\mathcal C$, defined in Theorem 1 for $\lambda\ge0$, is extended to negative prices by the $q$-derivative.
3. **N1085-1113, mesh bias is large.** Cuts on a mesh $w/4$ miss much of the fitted noise. For $\theta=1$, $p=0$, the simulated excess $d-d(1)$ was 0.46, 0.66 and 0.82 for meshes 1/4, 1/8 and 1/16, and it had not settled. The table is thus about a coarser family than the theorem. N1110 mentions the bias but not its size, and E307-309 quotes 51, 13 and 2 percent without mentioning the mesh. *Repair:* state it in both places, or rerun on finer meshes.
4. **Wording only.** (a) N705: say once that $D_k/T\ge b_k^2$ holds for $T\ge T_0$, as `Row.oracle_limit` allows. (b) N790: list the order of choices at the start of the bullets: $p$, $\epsilon,\eta$, $M$, neighbourhood, $T$. (c) N617: $d$ is continuous at 1 but appears to approach $d(1)$ only like $\sqrt{1-z}$, possibly with a logarithm (simulation). One sentence would warn readers that (1) sets in slowly near the endpoint.

None of these affects the theorem.

### Numerical check

Program `sim.cpp`: $f(x)=0.05+1.9x$, $c=1.2$, $T=80$, multinomial data, exact counts by dynamic programming (60 samples), against $d(z)=\int f\,\mathcal C(\theta_x,p/f)$ from separate Brownian simulation, all on mesh $1/4$.

| $p$ | $z$ | $D_k/T$, sample | $d(z)$ | with $p$ instead of $p/f$ |
|---:|---:|---:|---:|---:|
| -4 | 0.930 | 1.771 | 1.765 | 1.782 |
| 0 | 0.833 | 1.803 | 1.812 | 1.813 |
| 2 | 0.657 | 2.104 | 2.089 | 2.069 |
| 4 | 0.565 | 2.483 | 2.488 | 2.449 |
| 8 | 0.470 | 3.213 | 3.224 | 3.154 |
| none | 1 | 1.516 | 1.520 | |

The scores agree within 0.03. For $f=0.2+1.6x$ the differences fell in general from $T=40$ to $T=80$. This supports the formula, negative prices included. I did not compute standard errors, so the preference for $p/f$ over $p$ rests on the algebra in point 6, not on the table.

### Taken on trust

The Lean proofs behind the cited statements, the KMT coupling (I read the existence statements in `HaarRisk/PaperKmt.lean`, not the vendored proof), and standard Gaussian maximal inequalities. I did not referee sections 2-4, 7 or 8, or rerun `full_range.cpp`.

## Referee report: count-optimism.md section 7 and fit-then-count.md section 5

**Verdict.** I found no false claim and no gap that needs a new idea. All claims are correct under the stated hypotheses. A few steps are terse, and I give the missing lines below. This is an AI agent's reading. No human has checked it.

CO is `count-optimism.md`, FC is `fit-then-count.md`, WP is `width-and-price.md`.

### Verdict per claim

Standing hypotheses H: $f>0$ continuous, nonconstant, $C^1$ up to the ends of finitely many pieces (so Lipschitz); real cuts; empirical heights; total score within one unit at every feasible $k$; $w=o(n^{-1/3})$; $\log^+(1/(nw))=o(\log n)$.

| Claim | Verdict |
|---|---|
| FC (4) and table: scale $t_y,\Lambda,h,d$, profile $v$ in three regimes (H) | Correct |
| FC (8): cross term, all partitions at once | Correct |
| FC scan bounds: long bins ($k\le C_0d$), single or paired short bins | Correct |
| FC noise bin at a prescribed location | Correct |
| FC (5), (6), (10): count curve in mean on compact ranges of $k/d$ | Correct |
| FC (7): both tails, all $k\le1/w$; $L^1$ hindsight limit | Correct |
| CO (10) and selection step | Correct, matches Lean |
| CO (11): concentration at every $k\le1/w$, including $k>n$ | Correct |
| CO (9), $L^1$ limits, count limits, loss at $w=1/n$ | Correct |
| CO linear density: unique minimum, $k_n$, $1/(12k_n^2)$, optimism $o(h^2)$ | Correct |
| CO (12): $w=1/(100n^2)$, all $n\ge200$ | Correct, all constants hold |
| WP section 4: $0.361$ against $0.273$, loss at $w=1/n$ | Correct, see findings 1 and 2 |

### The points where I expected trouble

**Scale.** With $\psi(s)\le s^2/2$, $\Lambda\ge2\ell$. If $m=nw\to0$ then $\ell\ge\frac23\log n$, so $\log(\ell/m)=o(\ell)$ and $\Lambda=n^{o(1)}$. If $m\ge1$, $\Lambda\le C(\ell+\ell^2/m)$. All later uses of $\log\Lambda=o(\ell)$ and $t_1\to\infty$ are justified, also when $\ell$ grows slowly.

**Scan.** (9) is Bennett's inequality with variance $y$ and bound $1/\sqrt m$. The box count is $C\ell^C/w=C\ell^Cd\Lambda^{1/3}e^\ell$, so the total excess divided by $T=d\Lambda$ is at most $C\ell^C\Lambda^{1/3}e^{-c\ell}\to0$. In rounding rule 2 the expected number of label tuples is bounded because $n\rho L\le1$. This handles bins with few or no observations. A run of $s$ short bins gives $\lceil s/2\rceil$ groups, and there are at most (long bins $+1$) runs per cell, as used.

**Prices.** For $V/2<p<V$, minimising over short bins gives the coefficient $2p-v$ where $v>p$. At $p=V/2$ the extra count is spent on pairs near a maximum of $v$, at net cost tending to zero. A nonunique price occurs only for a tie $v=p$ of positive measure where $a>0$. There $r$ is linear in $z$ with slope $p$. $H$ is strictly concave because $a>0$ on an interval. Pieces with $f'=0$ contribute zero bias from below, and $u$ is truncated below in the construction.

**Bias.** From (10), $(q^3-1)B/T\ge(q-1)H-o(1)$, so $B/T\to H/3$ from both sides, $r=pz-H/3$ and optimism $2pz-4H/3$.

**Upper tail.** For $k>1/(2w)$ the Chernoff exponent is of order $k\min(1,m)\ge c\min(1/w,n)$. This beats the $\sqrt n$ from removing Poissonisation and the sum over $n^{1+o(1)}$ counts. Also $1/(wT)=e^\ell/\Lambda^{2/3}\to\infty$.

**Sign exchange.** The function of the signs has gradient $(g-f)(X_i)-(g-f)(X_i')$ in coordinate $i$, so its Lipschitz constant is at most $\sqrt2$ times the root of the pooled sum. The pooled sample and the good event do not change when all signs flip, so one list serves both samples. Its maximum lies in $[-S_k,-S_k+1]$ since every listed $g$ is a feasible $k$-bin histogram. The constant 16 is right for signs $\pm1$. Centring works: conditional failure probability $n^{-A_0-10}$ against costs $O(n^3)$. In units of $T$, (11) is at most $n^{-1/6+o(1)}(1+\rho_k)$, using $R_k^0\le C(T+ED_k)$.

**Counterexample at $n=200$.** The scan bound is $124.81$ with exact constants, and $124.91$ with the rounded ones, below $125$. The pair bound is $0.010718>0.0107$. Then $0.0107(143-1/12)=1.529\ge3/2$, and the ratio is at least $1+\frac{3/2}{1/12}=19$. Both bounds improve with $n$.

### Findings, by severity

None affects a theorem.

1. **The displayed asymptotic at $w=1/n$ is numerically very poor** (CO 1166 to 1170, FC 510 to 512, WP section 4, "At $w=\frac1n$"). It replaces $\Lambda=t_1^2$, $\psi(t_1)=\frac23\log n$, by $(\frac23\log n/\log\log n)^2$. This is correct to first order, but the resulting loss is too small by a factor $2.2$ at $n=10^3$, $2.4$ at $10^6$ and still $2.1$ at $10^{200}$. Repair: state the loss as $\kappa\int|f'|^{2/3}(t_1^2/n)^{2/3}$, and give the closed form as its slow limit.
2. **Missing hypotheses in WP section 4**, same sentence. Repair: add "for $f$ as in Theorem 3, part 2".
3. **Terse but correct steps.**
   * CO 1218 to 1231: say that the bound on $B$ uses $n^{1/3}\log n\le MR_k^0$.
   * CO 1234: say that $nw^2\le n/k^2\le R_k^0$ because $kw\le1$. This is where $k\le1/w$ enters.
   * CO 1351: the length $3(1-x_0)/2$ needs $Fx_0\ge\frac12$, that is $x_0\ge\frac13$. It holds since $x_0\ge\frac12$.
   * FC 815: say that removing Poissonisation costs a factor $O(\sqrt n)$.
   * CO 1365: repeat that heights are empirical. The bound $P\hat g_k\le F$ uses $\int\hat g_k=1$.
4. **Status text to change**: CO 33 to 36, FC 429 to 430, and WP section 4 ("No one has refereed").

### Lean

I read `SmallWidth.lean` and the definition of `corrected` in `Regret.lean`. I did not build.

* `centered`, `localize`, `mean_upper` give (10) and the bound $\rho_j+(3A+3)\delta+EU+EV$ with the hypotheses in the note. They also need integrability and $D_j\ge0$, both trivial here.
* `bias_limit`, `curve` are deterministic statements about sequences. The note says so, and passes to them by its own argument in probability.
* `active_lower` needs $2p-v>0$, true for $p>V/2$. `price_gap` allows $\frac12\le x_0<1$, as used.
* `rare_gain`, `pair_regret`, `pair_inputs` contain exactly the constants of the note. The scan bound and the pair probability are hypotheses, as the note says.

The file contains no `sorry` or `axiom`.

### Entry, section 4

$\kappa(3/2)^{2/3}=0.27516\cdot1.31037=0.3606$. $C_1=\kappa\int f^{2/3}=0.2725$. For fast widths $v=f$, $\Lambda\sim L$, and the minimum of $r$ is at $p=\max f$, which gives the first number. The comparison is fair: same loss, same one-unit tolerance, and the price in Theorem 2 with $\alpha=1$ is proportional to height. The loss at $w=1/n$ follows from $v=1$ and $r_*=\kappa\int|f'|^{2/3}$. Theorem 3 part 2 follows from section 7 when $\log^+(1/(nw))=o(\log n)$ and from section 8 otherwise, by subsequences.

### Checked independently

* By hand: all steps listed above.
* Numerically (`curve.py`): the cell minimisation on 200 random parameter sets; $r=pz-H/3$; $v/V\ge f/F$; and that $r$ for $\frac12+x$ is least at $p=V$ for $b=\infty,100,10,1,0.1,0.001,0$.
* Simulation (`pair.py`), $n=200$, 40,000 samples: mean largest middle contribution 106, two ends together 2.1, $\Pr(E_n)=0.0109\pm0.0005$. The bounds are 108.4, 16.4 and 0.0107.
* Simulation (`dp.py`), $w=1/n$, all counts, cuts on a grid of step $w/4$, $n=60$ and $120$: the largest standard deviation of $S_k/\sqrt{R_k^0}$ over $k$ is 3.4 and 3.7. This agrees with (11) but is too small a sample size to test (9). There the ratio of perfect CIC to hindsight is 1.75 and 1.35.

### Taken on trust

Section 8 of CO and section 6 of FC, the Lean proofs compiling, Theorem 2 of the entry, and the standard inequalities (Talagrand, Dvoretzky, Kiefer and Wolfowitz, Bernstein). I did not test the constant in (6) by simulation, since the logarithms make it out of reach.

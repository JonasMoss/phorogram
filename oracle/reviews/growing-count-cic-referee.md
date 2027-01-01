# Referee reports on growing counts, one sample and likelihood

*Three AI agents, each working alone, reviewed the new parts of the CIC work at commit 08538e8f. No human has read the proofs or these reports. The findings on the text have been acted on. Line numbers refer to that commit, where all three parts were in `count-optimism.md`. The one-sample part is now [one-sample-cic.md](../notes/one-sample-cic.md) and the likelihood part [likelihood-count.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/likelihood-count.md). The program of the second referee is [rounding.cpp](../sim/cic/rounding.cpp). The others were not kept.*

## Referee report: "Does perfect CIC take the largest count?"

Commit 08538e8f. N is `oracle/notes/count-optimism.md` (lines 1336 to 1610), K is `oracle/notes/knot-tilt.md`, E is `oracle/entries/width-and-price.md`. The referee is an AI agent. No human has checked this.

**Verdict.** All Paper claims are correct as stated. I found no gap in the subsection. One sentence elsewhere in E section 4 has a sign error.

### Verdict per claim

Standing hypotheses: $f=1/2+x$, least squares, empirical heights, real cuts, $n^{1/3}w\to c\in(0,\infty)$. $d_c$ is the limit curve in $nw$ units.

| Claim | Verdict |
|---|---|
| Finite example $n=T^3$, $w=1/T$, $T\ge2$ | Correct |
| $c\downarrow0$: $z_c\sim c/(18\log(1/c))^{1/3}$, $d_c(z_c)\sim\frac c{12}(18\log(1/c))^{2/3}$, uniformly over $Z_c$ | Correct |
| $d_c(1/500)<0.83<d_c(1)$ for $0<c\le1/50$ | Correct |
| Homogeneous $\sqrt\epsilon$ bounds, uniform for $t$ in compacts of $(0,\infty)$ | Correct; add a sentence (finding 2) |
| $d_c(z)>d_c(1)$ for $1-\eta_c<z<1$, every $c>0$ | Correct |
| $p_z\to-\infty$ as $z\uparrow1$ | Correct |
| Joint continuity; $(d_c(z)-d_c(1))/(1-z)\to\infty$, locally uniformly in $c$ | Correct |
| At the first $c$ where the largest count is optimal, it ties a separated interior minimum | Correct |
| Simulation | Rows I ran reproduced |

### What I redid

**Diagonal.** With $w=c_jn_j^{-1/3}$, the condition $nw/\log n\ge j$ gives $m/\ell\to\infty$, because $\ell=\log(1/c_j)\le\frac23\log n$. Hence (4) of `fit-then-count.md` section 5 holds with $v=f$ and $\Lambda\sim2\log(1/c_j)$. A tolerance of one unit is allowed in both theorems. Tail bound (7) and uniqueness there fix the limit, and substitution gives both equivalents. Arbitrary $z_j\in Z_{c_j}$ gives uniformity.

**Explicit range.**

* All coupling and bridge errors are as stated and vanish.
* A bin starting in a cell of length $h$ stays within three cells, so the Brownian time is at most $9h/2$. The rise and the fall each have tail $2e^{-u/9}$, so $\Pr(Y>u)\le4e^{-u/9}$ and $E(Y-81)_+\le36e^{-9}$. At most $2T+O(\log T)$ cells give $81/500+72e^{-9}=0.17089$.
* Drift $-2r/3$ per unit of clock time gives mean $3/(4r)=12.5$ on each side, so $EM_x\le25$.
* $-2X_I=a\int_I[2U^0-U^0(l)-U^0(u)]$, and $a\sum|I|^2\le\sqrt{12TB}$ since $B=a^2\sum|I|^3/12$ exactly here.
* The equal-width trial costs at most $c^3\cdot500^2/12\le1/6$.
* The quadratic inequality gives $b\le0.6462$. Then $d_c(1/500)\le0.8171$. The stated roundings give $0.821<0.83$.

**Near the endpoint.** Up to sign and the price, $A$ in K is the training score of N, so K is quoted correctly. (1) and (2) of K give both $\sqrt\epsilon$ bounds, since $EC=EA$ on the equal-bin trial. In $H_t(P)=\min_y\{\bar s_t(y)+Py\}$, $y=1$ is excluded because $A\sqrt\epsilon$ beats $|P|\epsilon$. Any minimiser is supported by $P$, so $C_t(P)=\bar d_t(y)$.

**Uniformity in $t$ does follow from K's proof.** I checked each place where $t$ enters.

* The ramp bound is free of $t$ before the factor $2t$.
* $V_j$ defined with the smallest slope $t_0$ dominates all the others. The remainder has prefactor $\frac{16}3\sqrt t$ and is $O(m\epsilon^{2/3})$.
* The lower bound's block error has bounded coefficients, and $E|t+\sqrt2Z|-t$ is continuous and positive.

**Transfer to the sample curve.** Integration gives $h(p)<s(1)+p$ for finite $p$. Bins of length two give $h(p)-pz\le C+p(1/2-z)$, which excludes $+\infty$.

**Derivative.** Support at $z$ gives $\int y_t(p_z/v)\,dx\le z$, and the claim follows as written. The set of $c$ with $1\in Z_c$ is relatively closed and misses $(0,1/50]$. Minimisers from below stay away from 0 and 1, so the tie is interior.

### Findings, by severity

1. **E290, sign error.** "It is the slope of the best score as a function of the number." In E scores are minimised, and $s(z)=\max_p\{\ell(p)-pz\}$ has slope $-p_z$. *Repair:* "It is **minus** the slope of the best score".
2. **N1483 to 1485, terse.** K535 picks the $n$ with the largest mean concatenated score, and that $n$ can depend on $t$. The claim that block sizes do not depend on $t$ is true only of the trial sizes: $n=m$ for bounded $m$, and $n$ from K's (3) otherwise. *Repair:* say this, and say that the subsequence argument runs over $(\epsilon_j,m_j,t_j)$.
3. **K's referee status could not be traced.** K203 says that an AI agent refereed the theorem. I found no report in `oracle/reviews` that names this note. *Repair:* link it.

After this report, "no AI referee" at N1341 and E305 can be updated.

### E section 4

The bullet on the largest count (E304 to 308) is correct.

### Numerical checks

A shortened `packed.cpp` reproduced the committed rows I compared exactly ($m=64$, $T=240$, $c=0.4,0.5,1$). My own program with other seeds gave the following. The SEs for $c\le0.02$ use two batches only and are rough.

| $c$ | $p$ | mesh | $T$ | count/length | loss (SE) | table |
|---:|---:|---:|---:|---:|---:|---:|
| 0.4 | 9 | 256 | 240 | 0.109 | 0.827 (0.019) | 0.855 |
| 0.5 | 8 | 64 | 240 | 0.138 | 1.000 (0.008) | 1.017 |
| 1 | 5 | 256 | 240 | 0.312 | 1.653 (0.013) | 1.691 |
| 1 | -80 | 64 | 240 | 0.997 | 1.314 (0.010) | 1.331 |
| 0.02 | 14 | 4 | 4000 | 0.0046 | 0.049 (0.001) | none |
| 0.02 | 200 | 1 | 40000 | 0.0019 | 0.203 (0.002) | none |
| 0.005 | 15 | 1 | 20000 | 0.0012 | 0.0132 (0.0001) | none |

* For $c=1$, $p=5$ the difference is about 2.3 combined standard errors. One of five seeds at $p=-80$ gave 1.274 (0.012), and the other four gave 1.305 to 1.318.
* At $c=0.02$, $p=200$ the count density is near $1/500$ and the loss far below 0.83.
* The asymptotic optimum is $(0.0048,0.028)$ at $c=0.02$ and $(0.0011,0.0087)$ at $c=0.005$. The counts agree. The losses are still 1.5 to 1.7 times too large at the few prices tried.

### Taken on trust

Section 6 up to "Estimating growing-count optimism", section 7, and `fit-then-count.md` section 5. In K, the bounds (3), (4) and (6): I read their proofs for dependence on $t$ and checked the formula for $J(v)$ numerically, but did not referee them again. The KMT coupling and the Lean files.

## Referee report: one-sample optimism, equal bins and grids

Commit 08538e8f. The referee is an AI agent. N is `oracle/notes/count-optimism.md`, E is `oracle/entries/width-and-price.md`.

### Verdict

**The mathematical claims are correct.** I found no gap. The main finding is practical: the rule as displayed (N1059, N1069) is not the rule that was simulated, and it selects clearly worse at $n=32768$ and $n=262144$.

Common hypotheses: $f>0$ nonconstant $C^1$, $n^{1/3}w\to c\in(0,\infty)$, $b\to\infty$, $2b\le n$, blocks chosen independently of the data, tolerances $o(1/(nw))$ and $o(1/(bw_b))$.

| Claim | Verdict |
|---|---|
| $U_j$ equals the paired estimator, $EU_j=O_b(j,w_b)$, multiplier $(b/n)^{2/3}$ | Correct |
| (P), realised and expected gap, and the version on $z_k\ge\delta$ | Correct |
| Rounded floor, interpolation, averages of overlapping pairs | Correct in the limit, see finding 1 |
| $nwL_{\tilde k}\to d_*$ in $L^1$, ratio to 1, count location | Correct |
| Relative accuracy on $z_k\ge\delta$ | Correct |
| Both statements after selection, and the one for unique $z_*$ | Correct |
| Equal bins: $e_*$, $z_{\rm eq}$, joint limit $\min(d_*,e_*)$ | Correct |
| Grids with any $r,r_b\to\infty$ | Correct |
| Simulation text and table | Agree with the output file, and with my program where I ran it |
| E section 4 | Correct after adding the hypotheses on $f$ |

### Findings

**1. Moderate: rounding $1/w_b$ matters (N1057-1080, N1720-1751, E334-345).** With $w_b=w(n/b)^{1/3}$, $T_b$ is usually not an integer. The largest block fit then has slack that the packed full fit lacks, so the penalty at $k=T$ is too large. The program instead uses floor $1/B$, $B=\mathrm{round}(T/\sqrt[3]2)$. My runs ($c=1$, $r=4$, units $n^{2/3}$):

| $n$ | Block floor | CIC 1 | CIC 7 | Hindsight | Penalty / gap at $k=T$ |
|---:|---|---:|---:|---:|---:|
| 32768 | $1/B$, $B=25$ | 1.253 | 1.196 | 1.007 | 1.91 / 1.94 |
| 32768 | $w_b$, $T_b=25.4$ | 1.372 | 1.346 | 1.007 | 2.43 / 1.94 |
| 262144 | $1/B$, $B=51$ | 1.205 | 1.139 | 1.044 | 1.90 / 1.95 |
| 262144 | $w_b$, $T_b=50.8$ | 1.381 | 1.345 | 1.044 | 2.54 / 1.95 |

Standard errors of the losses are at most 0.008 for the first $n$ and 0.013 for the second. At $n=32768$ I also crossed the two choices: nearest $j$ or interpolation makes little difference, the floor does. The limit is unaffected, since the slack is less than one bin. *Repair:* recommend the rounded floor when $T$ is an integer. Say at N1706 and E343 that the simulation uses it, and that the unrounded floor did worse.

**2. Minor: hypotheses missing in E334-337.** The paragraph gives only the width. For $f=1$ hindsight has loss zero, so there is no ratio. *Repair:* "for $f$ and fits as in part 1 of Theorem 3".

**3. Minor: small counts.** Interpolating from $U_1=0$ biases the penalty at $k=2$: 0.78 against 1.39 at $n=32768$. (P) allows this and N1101 warns about it. One sentence at N1751 would help.

**4. Wording.**

* N1212: "bounded away from zero" holds for large $n$ only.
* N1285-1289 names selection only. The relative accuracy also holds on grids. Take the bias-minimising cuts on the grid.

### Checks of the proof

* **Identities.** $G_k=2nw(P_n-P)(\hat g_k-f)=2(N-X)/T$. Expanding $U_j$ gives the four terms of N1149 with the right signs. The reference has mean zero, so $EG_{\tilde k}=nwO_{\rm sel}$.
* **Coarse refinement.** A piece of length in $[H,2H]$ meets at most three cells, also at the truncated end. So the refined noise is at most $CTZ_H/H$. The restored means cost $\sqrt{B\cdot CTZ_H/H}$, and $z_k\sqrt{B/T}\le C(1+\sqrt Z)$ by (4). This gives $C_H\delta+C/\sqrt H$. The bridge is $O(\sqrt H)$ as $H\le T$.
* **Continuity at zero.** (1) along $z_k\to z<\delta$ gives $|\gamma(z)|\le C_H\delta+C/\sqrt H$.
* **Validation noise.** The variance is at most $4u_j^2bw_b^2\|f\|_\infty L_{X,j}$. The summand is at most $Cw_b+C\sqrt{(1+Z_X)/b}$, and $b^{-1/2}=o(w_b)$. At most $T_b$ counts and two signs give $\log(2T_b)$. Given $X$ all its fits are fixed, so the union bound is legitimate.
* **Transfer.** For $x=z_kT_b\le T_b$, the nearest feasible $j$ and both interpolation points satisfy $x/j\le2$ and $|j-x|\le1$.
* **Dependence.** Directions and pairs are combined by the triangle inequality in $L^2$. Penalties and full fits are compared pathwise.
* **Square roots.** Correct from $D_k/T\ge b_0/z_k^2$.
* **Lower bound on optimism.** The trial cuts are deterministic, so $EX=0$ and $E(D_k-S_k)\ge EN-o(T)$. Also $\sum_Ip_I(1-p_I)/|I|\ge(\min f)(k-1)$.
* **After selection.** $Ez_{\tilde k}^{-2}\le nwEL_{\tilde k}/b_0$ is right. It also gives uniform integrability for unique $z_*$.
* **Equal bins.** The Gaussian weights sum to $k\int f=k$. The variance of $X$ is at most $\|f\|_\infty B$.
* **Grids.** Since 1 is a multiple of $1/r$, rounding down keeps every gap at least one and keeps $\lfloor t\rfloor$. So each $\omega_i$ serves at most one cut. $E\omega_i^2$ is at most a constant times the squared coupling error, the bridge term and the Brownian modulus at $1/r$. This is uniform in $i$ and needs no rate.

### Simulation and code

My program draws raw observations and does not use the repository code. At $n=32768$, $c=1$, $r=4$ (6000 samples, rounded floor, interpolation), with the repository value in brackets:

* CIC 1: 1.250 (1.249). CIC 7: 1.195 (1.196). Equal: 0.981 (0.973). Both: 1.000 (0.989). Joint: 0.642 (0.644).
* Hindsight: 1.005, SE 0.003 (0.993). The repository's other experiment gives 1.004.
* At $k=16$ the pair has mean 2.656 and SD 0.617, against a gap of 2.704. From $k=8$ to $k=28$ the printed means agree within 3 percent.

I read `full_range.cpp` and found no bug.

* The parity masks 1 to 7 give balanced 4/4 splits. Halves are disjoint within a split.
* The pair, the factor $T/(2B)$, the clipping at 1 and $B$, the common baseline of the two lists, the conditional reference and the exact endpoint mean are right.

The percentages in E342-344 follow from the output.

### Taken on trust

The part of section 6 before N1043, including (1), (3), (4), the coupling and the Lean results. Also the small-$c$ asymptotics behind N1277. I did not rerun `full_range.cpp`.

## Referee report: section 9 of count-optimism.md (commit 08538e8f)

AI referee. No human has read this. Line numbers refer to `oracle/notes/count-optimism.md`.

### Verdict

**Correct after small repairs.** I found no false claim and no circular step. One estimate in the replacement argument does not follow as written (finding 1). It has a two-line repair. The crux, excluding empty gaps after selection, holds up. The scope is one density, $f=1/2+x$, with an unspecified and large $K$.

### Verdict per claim

| Claim | Verdict |
|---|---|
| Reduction (18) to (20), odd and even $k$ | Correct |
| $k\ge2n+1$, up to $1/w$ | Correct |
| (21), unique maximiser | Correct |
| Scan bounds | First-moment exponents correct. The high-probability upgrade is sketched, see "on trust" |
| Upper trial | Correct |
| (22) and count tails | Correct |
| Price (23) | Correct |
| Replacement (24), (25) | Correct after repair 1 |
| (26), (27), hindsight limit | Correct given (24) |
| (28) to (31), CIC limit | Correct given (24) |
| Final constant | Correct |
| Every $w\le n^{-K}$ | Correct for some large $K$, not computed |
| (34) at $w=1/n^2$ | Correct, and it does not claim same-sample loss |

### Findings

**Major.** None.

**Minor 1, lines 2969 to 2971.** The new winner has a gap containing the planted spacing, with ends up to about $n^{.005}$ from the cell. Its neighbours are shown to have mass at least $n^{.01}$. The gap is then shrunk to the plant by moving its ends. The estimate at line 2891, with $u\asymp n^{.005}$ and long mass $Y=n^{.01}$, gives
$$(u+L)\sqrt{L/Y}+(u+L)^2/Y\asymp\sqrt L,$$
not $o(1)$. The extension at line 2897 covers only moves of size $O(U)$. The second property leaves a margin of only 2, so this matters.

*Repair A.* Run the neighbour test with $n^{.012}$ in place of $n^{.01}$. Absorption into a gap of mass at least $n^{.025}$ still costs $O(\sqrt L\,n^{-.0005}+n^{-.001})=o(1)$. Moving ends by $n^{.005}$ then costs $O(\sqrt L\,n^{-.001})=o(1)$.

*Repair B.* Keep $n^{.01}$ and use the centred change. With $\delta=\log(r/y)=O(\sqrt{L/Y})$,
$$\Delta A=\delta(dr-dy)+O(\delta^2dy+(dr-(r/y)dy)^2/Y),\qquad |dr-dy|\le C(\sqrt{uL}+L),$$
which is $O(Ln^{-.0025})$.

**Minor 2, lines 3221 to 3228.** $K$ is never quantified. The note asks for failure probability $n^{-20}$ for the spacing event, which by the pair bound needs $b_1\ge22$. So $K>4b_1$ already means $K>88$, and (33) may raise it further through $C_c$. The order of choice is sound: $c$, then $b_1$, then $C_c$, then $K$, and none of the first three depends on $K$. Say that the proof gives only a very large $K$. A smaller failure exponent would do, but I did not optimise it.

**Minor 3, open range.** Line 3443 and line 441 of the entry list the open cases as "near $w=n^{-2}$ and $w=1/n$". Section 9 settles same-sample loss only for $w\le n^{-K}$. Everything between $n^{-K}$ and $n^{-2}$ is open too. Lines 3330 to 3331 say this correctly. Use that wording in both places.

**Minor 4, summary, lines 41 to 46.** It does not say that the result is for $f=1/2+x$ only. Add the density.

**Minor 5, entry, line 282.** "Fit by raw likelihood" omits the one-unit tolerance on the total log likelihood.

**Cosmetic.** In section 9, $b$ is both the spacing exponent and $(\int a^{1/3})^3$.

### What I checked

**Precision with a singleton reward of size $n^2$.** Each spike of width $w$ earns exactly $\log(1/(nw))$. The tolerance of one unit is additive, so it passes to $F_j$ unchanged. The term $j\log(1/(nw))$ is deterministic on the good event and cancels in $V_k-EV_k$. The bad event contributes at most $n^3$ times an arbitrarily small power of $n$. For arbitrarily small $w$, lines 3313 to 3324 handle the mean correctly.

**Even $k$.** Moving the free cut to an observation gives $j+1$ marks. Two adjacent gaps of total length at most $2/(j+1)$ exist, so one mark can be removed at cost $O_c(L)$ in reward and $O(L^2)$ in loss. The case $k=2n$ is included.

**Training curve.** With $a=f'^2/(24f)$ the bias of $ud$ balanced gaps is $Tb/u^2$. Short gaps earn $x$ per group and number at most $\min(z-u,z/2)$ groups. This gives (21).

**Replacement.** The exponents work. High gaps number about $dn^{.004}$ up to logs. A disjoint neighbour above $.15x$ within $n^{.025}$ costs a further $n^{-.075}$. Cell counts beyond $.14\sqrt{UL}$ cost $n^{-.0098}$, leaving $dn^{-.0058}$. The sum in (25) is $L^{.85}$ for $r\le L^{1.35}$ and $L^{.65}$ beyond. Copying a path with at most one nearby mark back to the old sample is valid, since the affected gaps have mass at least $n^{.005}-O(U)$. Three or more nearby marks always leave a gap disjoint from the plant, which the merge test removes at any price from $.499x$. Hence $EH\le CL^{.9}EQ$ up to the error.

**Hindsight.** A path with $D\le CT$ has $Q=O(d/L)$ large empty gaps, since each costs order $L^2$. The reward $t(L^{-.95}H-Q)$ then gives $H=O(dL^{-.05})$. The ratio bound $2/5$ for runs is right.

**After selection.** This is not circular. $\mathcal J_n$ is deterministic. $EQ=o(d/L)$ there comes from mean loss alone, and transfers to the charged winners. Their derivative bounds $EW_{-t}$ from below. Smoothness (31) then bounds $EW_t$ from above. Testing $W_t$ with any near-optimal path forces $o(d/L)$ empty gaps on **every** such path. The total variation per block is $n^{-.0255}$, and the sum over blocks is $dn^{-.0215}$, which is $o(d/L)$. The shortfall $dn^{-.08}$ is $o(td/L)$ because $t=n^{-.072}$.

**Constant.** At $u_0=(2b)^{1/3}$ the loss is $Tu_0/2$, and $T/n=(x/n)^{2/3}$. Since $(2b)^{1/3}=\int(f'^2/(12f))^{1/3}$, the KL loss is
$$\tfrac12\int\Bigl(\tfrac{f'^2}{12f}\Bigr)^{1/3}\Bigl(\tfrac{2\log n}{3n}\Bigr)^{2/3}.$$
For $f=1/2+x$ the integral is $0.4458$.

**Large counts, polynomial widths.** At most $\epsilon n/L$ observations lie outside spikes, so occupied bins have true mass below $1/2$ and $D_k\ge nL/2-O(n)$, for all these $k$ at once.

**Lower scale.** With $w=\min(n^{-K},b_n/n)$, $w/b_n\to0$ and matching still holds. So no positive lower scale is necessary for this density.

**(34).** The bounds $R_k^0\le CL\rho_k$ and $|V_k-EV_k|\le CL^2\sqrt{R_k^0}$ give an error $O(L^3/\sqrt{R_k^0})\to0$. The conclusion concerns $E\rho_{\hat k}$, the risk on fresh data. It says nothing about $ED_{\hat k}$ or $E\min_kD_k$, and the note says so.

### Numerical tests

* `ident.py`: (18) and the exact form of (20) agree with a directly evaluated histogram, $n=40$, $w=10^{-40}$, to $10^{-19}$.
* `stretch.py`: (29) gives 5.540, finite differences 5.470. The allowed error is about 0.50 before constants.
* `dp.cpp`, `an.py`: exact optimisation of (18) for odd $k$ only. Means come from the same replicates that are scored, so the CIC column can be slightly optimistic. Loss is total, $n\,\mathrm{KL}$.

| $n$ | runs | counts $j$ | $u_0d$ | $g_0T$ | $E\min_jD$ | $\min_jED$ | perfect CIC | ratio to hindsight |
|---|---|---|---|---|---|---|---|---|
| 300 | 300 | 0 to 150 | 1.9 | 3.6 | 6.16 | 6.66 | 7.11 | 1.15 |
| 2000 | 60 | 0 to 40 | 3.3 | 8.3 | 13.81 | 16.46 | 16.52 | 1.20 |
| 10000 | 40 | 0 to 12 | 5.2 | 16.1 | 25.77 | 30.72 | 30.72 | 1.19 |

The predicted structure is visible. Loss is least just below $u_0d$, then jumps because of empty gaps. At $n=10000$ the empty loss is 1.7 at $j=4$, 41 at $j=6$ and 176 at $j=12$. Perfect CIC stops before the jump. At $n=2000$, $j=4$, forbidding empty gaps lowers mean loss from 53.5 to 25.4 (separate runs) and mean reward by about 0.4. The mean counts satisfy $EH\approx1.5EQ$ for $j$ from 3 to 12, consistent with (24).

The ratio does not approach one in these runs. With $d\le12$ they neither confirm nor contradict the limit. The scales $n^{.005}$ and $L^{24}$ in (24) to (31) separate only at astronomically large $n$, so those steps cannot be tested directly.

### Entry, section 4

It states the density, the mixing, the sufficiently large $\beta$, the open comparison at $w=1/n^2$ and the lack of a referee correctly. "No positive lower width scale can be necessary" is right for this density. Needed changes are findings 3 and 5.

### Taken on trust

* Section 7's concentration argument and the proof of (8) in fit-then-count.md. Both were refereed earlier. I checked only that their use for $\log f$ is legitimate.
* Talagrand's inequality, the $L^p$ Efron-Stein induction beyond its first step, and the Poisson insertion formula.
* The $m$-fold factorial moment upgrade of the scans (lines 2570 to 2587). I checked the first-moment exponents and the disjointness idea, not every size class. This is the least detailed step.

## Attainment and inefficiency at 0165689d

Three further AI referees independently reviewed [the CIC note](../notes/count-optimism.md)
at [0165689d](https://github.com/JonasMoss/phorogram/commit/0165689d).
These are edited summaries of their reports. No human has read these proofs or reports.
The referees used earlier theorems as stated. They did not rebuild Lean.

### Attainment

**Sections 10 and 11 pass. Section 1 needs a finiteness qualification.**
The referee checked the Lean hypotheses for the pilot and oracle floor,
taking their proofs, the mean count curves and (13) as given.

* With one candidate of infinite mean loss, $Z_n=0$ is possible while
  the root risk difference is undefined. Even a raw likelihood histogram
  on two fixed half-bins can give infinite population loss when a bin is
  empty. Section 1 now gives the finiteness assumptions explicitly.
  The pathwise argument then implies integrability of the selected loss.
* For a fixed nonuniform $H^1$ density the spline error satisfies
  $E e^2=o(n^{-2/3})$. The floor applies simultaneously to all real
  empirical partitions on one event of probability $1-O_f(n^{-2})$.
  There $\sqrt{L_{\hat k}/M}\le1+2n^{1/3}e/\sqrt{a_f}$.
  No independence, individual mean loss bound or list size bound is
  needed. The random-list application is a paper argument.
* The referee also checked the bounded and diverging width-scale
  cases in section 11, including oscillating sequences, the grid
  comparison and the constants for the linear density.

### Inefficiency and consistency

**Section 11 passes.** The second referee checked the deductions using
[Fit then count](../notes/fit-then-count.md) sections 5 and 6,
the threshold in section 8 and the spline result in section 10.

* For $n^2w\le M$ the selected points have separation at least $2/(3n)$
  and endpoint clearance at least $1/(3n)$. The gaps can accommodate the
  extra cuts through $k\le1/(2w)$. Above this range the grid gives
  $Q_k\ge n/(2M)-1/n$. Thus $L_k\ge a\min(k,n)-C$ simultaneously
  with high probability. Hindsight can use one bin, forcing its count
  below a constant $K$ on this event. On a length-$u$ interval with
  $|f'|\ge b>0$ the projection error is at least $b^2u^3/(12K^2)$.
* If $n^2w\to\infty$ the two subsequence cases exhaust all possibilities.
  At zero log-ratio limit, $2\ell\le\Lambda=n^{o(1)}$ and $\ell\to\infty$.
  At positive limit $nw\le n^{-\eta}$ eventually and $d\to\infty$.
  After extracting cluster limits both give $H_n\to0$ and
  $n^{2/3}H_n\to\infty$. The bounded case rules out consistency whenever
  $n^2w$ fails to diverge.
* The grid is feasible and its risk is $O(n^{-2/3})$. The unrestricted
  oracle can use it and has positive risk eventually by the oracle floor.
  At $w=n^{-3/2}$ for the linear density, $d=n^{1/6}$ and
  $4^{2/3}/(2\sqrt[3]6)=24^{2/3}/12$. Grid bias and variance give
  $13/12$, hence the factor $24^{2/3}/13$ in the risk ratio.

### Conditioning and the large-count bound

**Both results in section 9 pass.** The third referee checked the
large-count argument again, taking the sufficiency result and Poisson
pair limit of section 8 and standard empirical process results as inputs.

* The short-bin term cancels for any conditioning field containing its
  vector. The remaining bound is independent of $1/w$. The exceptional
  contribution has expectation $O(n^{-9})$. The regret bound
  $O((\log n)^{-11})$ is negligible relative to the lower bound
  of order $(\log n)^{-2}$.
* The close-pair coupling changes the record with probability at most
  $O(n^{3/2}h)=o(1)$, giving the claimed conditional convergence in
  $L^1$. Omitting global ranks matters. The tolerance is negligible on
  the Gaussian scale. When the three broad bins win, the smallest
  stated asymptotic separation from competitors is $2s-2H_3=1/216>0$.
* The isolation proof needs only separation of the selected points.
  Other observations in their bins increase the reward bound. The note
  now says this explicitly.

## RMG at width one over n

Three AI referees independently reviewed [the likelihood argument](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/likelihood-count.md#the-rmg-penalty-at-one-over-n)
at commit 9bd9403a. Line numbers below refer to that commit. This is
a summary of the reports and the checks of the repairs. No human has
read the proof or these reports.

**Capped rule, lines 1106–1348.** The referee found two errors and
accepted the corrections after checking the revised text.

* Lines 1161–63 claimed the pair bound for an arbitrary subset of
  bins. One can select isolated high-scoring spacings with intervening
  filler bins, losing the factor of two. The application only sums
  over a whole partition, where consecutive pairing works.
* Lines 1309–33 bounded $hR^2/n$ by a constant, although it equals
  $(2/3)L^{1/5}$. Both proof referees caught this. At displacement
  $s=Rv$ the scaled remainder is at most $C L^{-1/10}v^2$, apart
  from negligible skips. Increasing both barrier slopes by
  $C L^{-1/10}$ preserves the reflection estimate.

**Unrestricted hindsight, lines 1350–1681.** The referee checked
the conditional spacing laws, competing gaps, collapsed likelihood
and subset argument. The rational lower sum for (22) came to
$0.25382363779$ against a negative coefficient below $0.202$.
Lines 1641–43 overstated the binomial tail as $\exp(-\omega(d))$.
The corrected bound $\exp(-c d/\log L)$ suffices because the number
of exceptional sets times the number of counts is $\exp(o(d/\log L))$.
The referee rechecked this comparison and the walk repair above and
found both objections resolved.

**Removing the cap, lines 1683–1816.** The referee found no gap
conditional on the two preceding results. The residue classes
give a Hoeffding exponent at least of order $n^{0.8}/(\log n)^2$
before conditioning. The analytic tail bound decreases from about
$0.00684$ at $t=26$. The referee checked the convolution, gamma
crossings, chord directions, exponential overshoot, outward rounding
and truncation against [the certificate](../sim/lscount/rmg_bound.py).
All 114 intervals passed with python-flint 0.9.0, including a
second run with the threshold tightened from $0.99$ to $0.798$.
The largest bound was about $0.797378897969$ on $[4.9,5.0]$.
The committed check now enforces the tighter bound.

## Random correction at 2a894876

Three AI referees independently reviewed separate parts of the
[one-sample consistency argument](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/likelihood-count.md#consistency-of-the-random-correction).
Each rechecked the revisions in their part and found their concerns
resolved. The theorem and count window are unchanged. This is a
summary of their reports. No human has read the proof or the reports.

**Broad perturbation and secants.** The referee checked the sign
in (33), tangency at collisions, the trace estimate including the
omitted final spacing, and the change of measure in (34). Interval
concentration alone does not ensure that enough spacings receive
positive weight. The revision explicitly intersects the interval
event with the separated empty intervals event and bounds the
change of the weight sums up to the first possible switch. The
total variation bound decays as $n^{-.02}\mathrm{poly}(L)$ and
the Hoeffding exponent grows as $n^{2/15}/\mathrm{poly}(L)$.

**Short perturbation.** The referee checked the gamma density,
conditioning, widths, cell switches, the $A+J$ derivative and the
expected cost of active cells. The free-endpoint estimate excludes
near ties to the witness. Two other candidates could still tie
above it. The revised proof first uses the neighbour replacement
bound and optimality to identify a retained fitted witness as the
winner, then applies the switch test. The boundary count allows
for multiple ranks at one anchor.

**Block comparison.** The referee checked (32), count restoration,
both parities of short runs and the passage to a deterministic
price. The revision includes an endpoint deviance scan at every
artificial boundary. The additive interval bound by itself can
lose a factor of $\log L$ on small bins. The new comparison of
the two priced objectives makes the cost of the split count
explicit. No control of the distance between minimisers is needed.

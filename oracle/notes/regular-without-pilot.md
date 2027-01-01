# Regular histograms without a pilot

Status: work by an AI, not refereed. The polygon identity and the value $3/\sqrt{10}$ were rederived separately. **The shares are now proved**, with the best weights and expectations, in [regular-ranking.md](regular-ranking.md), and those of the fixed rules are in Lean on $[0,1]$. That supersedes the sketches here. [Section 8](#8-what-has-been-proved-since) lists what is proved where. Labels: **proved** = short complete argument from cited repo facts; **sketched** = main steps given; **conjectured**; **simulated**. Scripts are in [sim/regular/nopilot](../sim/regular/nopilot). The setting is that of [regular-second-order.md](regular-second-order.md), with targets (a) $L(\hat G)/\inf L\to1$, (b) $\mathbb EL(\hat G)\le\inf M+o(\gamma_n)$ and (c) $\inf M-L(\hat G)\sim\gamma_n$.

## Answer

**Taut string: no, not as it stands.** Its slope averages nothing: the bins of the string have the same order $n^{-1/3}$ as the regular bins. Used as $g$ in the closest-histogram rule it picks too many bins (25 to 50% at $n=10^8$), so it fails even (a) in simulation. Averaged over $k\to\infty$ pieces it works for (a), but then it is a pilot.

**No pilot is needed, however.** Scott and Terrell's biased cross-validation (1987),
$$\hat G=\arg\min_G\ \frac1h\Big(10\,n+\sum_j(N_{j+1}-N_j)^2\Big),\qquad(1)$$
gets the share $\rho=3/\sqrt{10}\approx0.949$ of the hindsight gain $\gamma_n$, for every $f$ under (S). Comparing counts up to $K$ bins apart raises the share to 0.986, 0.994, 0.997 for $K=2,3,4$, and to 1 when $K\to\infty$ slowly.

The formula is old (see [regular-prior-art.md](../../splines/notes/regular-prior-art.md), which checked it against Scott's slides). The second-order statement was not found in a brief search, which is no proof of novelty.

## 1. One number ranks the rules (sketched)

Write $V=2\|f\|^2/(n^2h)\sim\mathrm{Var}D(G)$. Take a criterion with, uniformly for $h\asymp n^{-1/3}$,
$$C(G)=\alpha M(G)+\text{const}+Z(G)+o_p(\gamma_n),\qquad\alpha>0\text{ fixed},$$
where the constant may be random but is the same for all grids, and $Z$ is a centered linear plus quadratic form in the sample. Let $\tilde Z,\tilde D$ be $Z,D$ minus their averages over the window of P3, and $\rho=\mathrm{corr}(\tilde Z(G),\tilde D(G))$ in the limit.

> **Claim.** Under (S), for the minimizer over the integer menu, $(\inf M-L(\hat G))/\gamma_n\to\rho$ in probability.

*Sketch.* As in P4 and P5 only $m_0^{3/4+o(1)}$ grids compete, whatever $\alpha$ is, and $M(\hat G)-\inf M=o_p(\gamma_n)$. So $-\tilde Z(\hat G)$ is $\mathrm{sd}(\tilde Z)\sqrt{\frac32\log m_0}(1+o(1))$, the largest value possible. For each fixed $(u,v)$ the union bound of P4 gives $\max_G|u\tilde Z+v\tilde D|\le\mathrm{sd}(u\tilde Z+v\tilde D)\sqrt{\frac32\log m_0}(1+o(1))$. Finitely many directions put all pairs $(\tilde Z,\tilde D)$ in an ellipse, up to $\epsilon$. At the point where $\tilde Z$ is extreme, the ellipse has only one value of $\tilde D$, namely $-\rho\,\mathrm{sd}(\tilde D)\sqrt{\frac32\log m_0}=-\rho\gamma_n$. The averages removed are $O_p(\sqrt{m_0}/n)$. $\square$

What must be written out: P5's comparison for $\tilde Z$ instead of $D$, and for a sum of a linear and a quadratic form.

So hindsight has $\rho=1$, a good plug-in of $A$ has $\rho=0$, and target (b) is $\rho\ge0$. Target (c) is $\rho=1$.

**Values.** Let $r=\int f'^2f/(A\|f\|^2)$: 0.77 normal, 0.50 Beta(2,2).

| criterion | $Z$ | $\rho$ |
|---|---|---|
| LSCV | $-D-2W$ | $-(1+3r)^{-1/2}$ |
| nested double bin $\|\hat f_G-\hat f_{G/2}\|^2$, debiased | $\frac43[D(G/2)-D(G)-2(W_G-W_{G/2})]$ | $-\frac16\big/\sqrt{\frac13(\frac23+\frac34r)}$ |
| plug-in $\hat h=(6/(\hat An))^{1/3}$ | (not of this form) | 0 |
| $\|\hat f_G\|^2+\hat Ah^2/6$ | $D+2W$ | $(1+3r)^{-1/2}$ |
| BCV (1) | $\frac16(D-D_1)$ | $3/\sqrt{10}$ |

Here $W_G=(P_n-P)(f_G-f)$, and $D_1$ is the noise of $\frac1{n^2h}\sum N_jN_{j+1}$. $2W$ has variance $rV$, the same order as $D$, and is almost independent between grids. A direct check of the correlations at $m_0=1000$ (corr.py, 500 samples, simulated / formula):

| | LSCV | energy | double bin | BCV | (2), $K=2$ | (3) |
|---|---|---|---|---|---|---|
| Beta(2,2) | -0.631 / -0.632 | 0.631 / 0.632 | -0.283 / -0.283 | 0.948 / 0.949 | 0.899 / 0.901 | 0.981 / 0.982 |
| tent | -0.535 / -0.537 | 0.535 / 0.537 | -0.256 / -0.255 | 0.946 / 0.949 | 0.897 / 0.901 | 0.980 / 0.982 |

**LSCV therefore fails (b) as well as (c).** It loses $(1+3r)^{-1/2}\gamma_n$ against the best fixed grid. The cause is exact algebra: $\mathrm{LSCV}=L-2D-2W+$ const, up to $O(1/n)$ relative terms. It attains (a).

**Caveat outside (S).** LSCV is unbiased for $M$ on every density, up to the constant. In the example P6 it finds the dip in $M$, and BCV cannot see it, since (1) assumes the bias is $Ah^2/12$. There BCV loses much more than $\gamma_n$. (Sketched. The spline rule also claims (c) only under (S).)

## 2. Lag criteria

$T_l=\frac1{n^2h}\sum_jN_jN_{j+l}$, $S_l=\frac1{2n^2h}\sum_j(N_{j+l}-N_j)^2$. On $[0,1]$ only pairs inside, and there the rules must be written with the differences $S_l$ and not with raw $T_l$ (see [regular-ranking.md](regular-ranking.md)). On the line all bins, empty ones included.

**Mean (proved, by P1 applied to local means of $f'$).** Under (S)
$$\mathbb ES_l=\frac1{nh}+\frac{l^2}2Ah^2+\text{const}+O(n^{-5/6}).$$
For general $f\in H^1$ the relative error is $o(1)$.

**No $W$ (proved).** The linear part of $S_l$ is $(P_n-P)$ of a second difference of $f_G$. Its standard deviation is $O(n^{-1/2}h^{3/2})$ up to logs, far below $\gamma_n$. This is why no slope is needed. The cross term $W$ cancels as soon as the coefficients of $T_0,T_{\pm1},\dots$ sum to zero.

**Rule (2).** For weights $b_1,\dots,b_K$ with $2\sum b_l=1$ and $\alpha=12\sum l^2b_l>0$,
$$C_b(G)=2\sum_{l=1}^Kb_lS_l+\frac{\alpha-1}{nh},\qquad \mathbb EC_b=\alpha M+\text{const}+O(n^{-5/6}).\tag{2}$$

**Its share.** The averaged kernel of $T_l$ over the phase of the grid is a triangle at $l$. So a combination $\sum a_lT_l$ has residual variance $\frac V6\sum_l(a_l-a_{l+1})^2$, and
$$\rho_b=\Big(1+\frac{\sum_{l\ge1}(b_l-b_{l+1})^2}{(1+b_1)^2}\Big)^{-1/2},\qquad b_{K+1}=0 .$$

- $K=1$ is BCV: $b_1=\frac12$, $\alpha=6$, $\rho=3/\sqrt{10}$.
- Best $K=2$: $b=(\frac4{13},\frac5{26})$, $\alpha=12.9$, $\rho=0.986$. Best shares for $K=3,4,8$: 0.994, 0.997, 0.9995.
- $K_n\to\infty$ slowly (for example $\log\log n$) gives $\rho\to1$, which is (c), under (S) and with no tail condition. (Sketched: the claim of section 1 with errors polynomial in $K$.)
- $\alpha$ does not matter in the limit but does at real $n$: large $\alpha$ makes the noise of $C/\alpha$ small, so the rule follows $M$ and not $L$. $\alpha=1$ is calibrated to $L$. A compromise for $K=4$, $\alpha=3$:
$$b=(0.3384,\ 0.2028,\ 0.0345,\ -0.0756),\qquad\rho=0.982.\tag{3}$$

**BCV is a closest-histogram rule.** Exactly, with $\Pi$ the frequency polygon of the *same* histogram (flat in the outer half bins on $[0,1]$),
$$\|\hat f_G-\Pi_G\|^2=\frac1{12n^2h}\sum_j(N_{j+1}-N_j)^2,\qquad\text{so (1) minimizes }\|\hat f_G-\Pi_G\|^2+\frac5{6nh}.$$
(Proved: on each half bin the difference is linear from 0 to half the jump.) So the pilot is replaced by the polygon of the candidate itself. The last term pays for the polygon following the noise.

**The spline pilot is the same thing with many lags.** Let $\Pi_\delta$ be the projection on linear splines with knot distance $\delta$, not tied to $G$. Then
$$\|\hat f_G-\Pi_\delta\hat f_G\|^2=T_0-\langle\hat f_G,\Pi_\delta\hat f_G\rangle\tag{4}$$
is a lag criterion with weights spread over about $\delta/h$ bins, calibrated to $L$. This is the intrinsic histogram of the repo ([intrinsic-histogram.md](intrinsic-histogram.md)) on regular grids. It differs from the spline pilot, whose cross term is $-2\langle\hat f_G,\Pi_\delta P_n\rangle$. In (4) the coefficient is 1 and $W$ cancels by itself. (4) should attain (c) for $\delta\asymp n^{-1/4}$ (sketched; simulations agree).

**First order (proved from Q1, Q2, Q4).** On the menu $n^{1/3}/\log n\le1/h\le n^{1/3}\log n$, every rule (2) with fixed $b$ has $L(\hat G)/\inf L\to1$ in probability, for every nonuniform $f\in H^1$. The mean is $\alpha M(1+o(1))+$ const and the noise is $o_p(M)$ uniformly, by the inequality in Q2 for the kernel "at most $K$ bins apart".

**A blind spot.** (1), (2) and (4) see only the histogram. For a symmetric $f$ on $[0,1]$ and $m=2$ the two counts agree, and the criterion is absurdly small. The menu excludes this only for large $n$. In the simulation without a guard, BCV chose $m=2$ in all 40 samples from Beta(2,2) at $n=4000$. The guard used below keeps $m$ within a factor 3 of the LSCV choice. LSCV attains (a), so the guard is inactive in the limit.

## 3. How well must $A$ be known for (b)?

$M(h)-\inf M\approx\frac{m_0}{6n}\big(\hat A/A-1\big)^2$, so the bias cost is $o(\gamma_n)$ exactly when
$$\hat A/A-1=o\big(m_0^{-1/4}(\log m_0)^{1/4}\big)=o\big(n^{-1/12}(\log n)^{1/4}\big).$$
This is the condition in the remark after P8.

A U-statistic from first differences at scale $\delta$ has under (S) bias $O(\delta)$ up to logs, and standard deviation $O((n\delta)^{-1/2}+n^{-1}\delta^{-5/2})$. So any $n^{-11/30}\ll\delta\ll n^{-1/12}$ works. (Sketched.)

- **$\delta=h$ is allowed**: the error is then $O_p(n^{-1/6})$. The histogram's own neighbouring counts are good enough, and no second scale is needed.
- A polynomially finer grid, $\delta\ll n^{-11/30}$, is too noisy.
- For plain $H^1$ the bias has no rate, and $M$ itself is not $\frac1{nh}+\frac{Ah^2}{12}$ up to $o(\gamma_n)$. So a plug-in cannot give (b) there.

Solving $h=(6/(\hat A_hn))^{1/3}$ with $\hat A_h$ from the grid $h$ itself gives a cute rule: **choose the grid with $\sum(N_{j+1}-N_j)^2=8n$.** It targets (b). Rounding $\hat h$ to a geometric menu with ratio $1+n^{-1/12}$ leaves $n^{o(1)}$ candidates, so $D(\hat G)=o_p(\gamma_n)$. Without the rounding this is only a heuristic.

## 4. The taut string in detail

**Irregular case.** The string minimizes $\frac12\int g^2-\int g\,dF_n+\varepsilon\mathrm{TV}(g)$ ([taut-string.md](taut-string.md)). It is *not* sharp: its risk is $G/C\approx3.0$ times the oracle's ([taut-string-limit.md](taut-string-limit.md), Lean `taut_string_risk`). The optimal constant comes only after its slope is averaged over $k$ pieces, $k/\log n\to\infty$, and used as a pilot slope ([string-slope.md](string-slope.md), Lean `string_slope_consistent`, `string_sharp`). So what attains the constant is already a hidden pilot, with $k$ as its width.

**Equal bins.**

| use | (a) | (b) | (c) |
|---|---|---|---|
| string $s$ as $g$ | no (simulated) | no | no |
| polygon through its midpoints | no (simulated, small loss) | no | no |
| slope averaged over $k\to\infty$ pieces, in $K_{\hat s}$ | yes (proved) | conjectured under (S), piecewise monotone, $k$ near $n^{1/12}$ | same |
| tube tied to $h$, string of $\hat f_G$ over the menu | averages O(1) bins, so at best a fixed-$K$ lag rule | | |
| knot density or energy as $\hat A$ | needs a universal constant | conjectured possible | no |

- *P7 does not need $g\in H^1$ if one uses a slope.* The identity $L(H)=K_s(H)+2\int G_H(s-f')$ of [knot-density-slope.md](knot-density-slope.md) holds for every $s\in L^2$. It cannot be used for the string, whose derivative is a sum of point masses. For a step function $g$ the error is $2\langle\hat f_G,g-f\rangle$. Its only bound in general is $\|f_G-f\|\,\|g-f\|\asymp n^{-2/3}$, the size of the risk.
- *Averaged slope, (a).* On the menu $\sup_G\|G_H\|=O_p(n^{-2/3})$ up to the localization of Q10, and $\|\hat s-f'\|\to0$ by the Lean theorem. This gives (a).
- *Energy.* $\sum(\text{jump})^2/\text{distance}$ over the pieces is proportional to $A$ by scaling. Simulated ratios to $A$ are 2.5 to 3.0, still with a standard deviation of 0.3 to 0.6 at $n=10^8$. This is far too noisy. Even a good version would give $\rho=0$, or $(1+3r)^{-1/2}$ inside $\|\hat f_G\|^2+\hat Ah^2/6$.

Simulated, tube $n^{-1/2}$, 40 samples (tautsim.py). Loss is relative to $\inf M$. Hindsight would be below 1.

| $f$ | $n$ | string: $\hat m/m_0$ | loss | polygon: $\hat m/m_0$ | loss |
|---|---|---|---|---|---|
| linear | $10^6$ | 1.39 | 1.083 | 1.21 | 0.942 |
| linear | $10^8$ | 1.50 | 1.115 | 1.24 | 0.989 |
| Beta(2,2) | $10^8$ | 1.29 | 1.022 | 1.14 | 0.978 |
| tent | $10^8$ | 1.44 | 1.096 | 1.20 | 0.997 |

The string's losses do not fall with $n$. For the polygon the ratio $\hat m/m_0\approx1.2$ costs about 3% of $M$ in the limit, still hidden by the hindsight gain at these $n$.

**What does transfer is the form of the penalty.** The string prices $\sum|\text{jump}|$. BCV prices $\sum(\text{jump})^2$. With squares the noise adds a known constant $2n$ to $\sum(N_{j+1}-N_j)^2$, whatever $f$ is. With absolute values the noise part depends on $f$ and $f'$ locally.

## 5. Other routes

| route | (a) | (b) | (c) | why |
|---|---|---|---|---|
| LSCV, penalty $2m/n$, C$_p$ | yes | **no** | no | $\rho=-(1+3r)^{-1/2}$ |
| finer grid of the same data, $\|\hat f_G-\hat f_{G/k}\|^2$ | yes | **no** | no | $\rho<0$ for $k=2$. The noise of $G/k$ is added |
| polygon of the same grid + $5/(6nh)$ (BCV) | yes | yes | share 0.949 | section 2 |
| $K$ lags, or own-grid spline with knots every $k$ bins | yes | yes | share $\rho_K$, 1 as $K\to\infty$ | section 2 |
| average of shifted histograms as target | yes, if debiased | yes | share below 1 for a width of $O(1)$ bins | a lag rule at scale $h$ (sketched) |
| smoothed CV, pilot width $h'=ch^{3/4}$ | yes | yes | 1 expected | many lags. $c$ is not scale free (sketched) |
| spline pilot, leave-one-out | yes | yes | 1 | subtracting the mean of $T_m$ helps at $c=1$ |
| aggregation, convex weights | leaves the class of histograms | | | not pursued |
| Lepski | no | no | no | thresholds cost a constant factor (standard, not proved here) |

**A closed form for the spline pilot.** Exactly, $\|\hat f_G-g\|^2-\|g\|^2=\frac1{n^2h}\sum N_j^2-\frac2{n^2}\sum_{i,k}\bar k_G(X_i,X_k)$ with $\bar k_G$ the spline kernel averaged over the bin of the first argument. It uses positions inside the bins, so it is *not* a function of the counts. Replacing $P_n$ by the histogram gives (4), which is. With coefficient 2 on own counts, $\|\hat f_G\|^2-2\sum w_lT_l$, the term $-2W$ would remain and the share would drop to $(1+3r)^{-1/2}$.

## 6. Simulation

Gain over the best fixed grid in units of $\gamma_n$ (s.e.). 2000 samples at $m_0=20$, 800 at 60. Exact multinomial counts. Integer $1/h$ from the menu, cut above at $4m_0$. Rules that use only counts have the LSCV guard; the spline rules do not. "corr" subtracts the known mean of the noise term. "lag4" is (3), "intrinsic" is (4), "energy" uses $\hat A$ from neighbouring counts.

| density | $m_0$ | $n$ | hindsight | BCV | lag4 a=3 | lag2 a=1 | intrinsic c=1 corr | intrinsic c=2 corr | intrinsic c=4 corr | spline c=1 | spline c=2 | spline c=4 | spline c=1 corr | energy (own A) | 8n rule | LSCV |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| normal | 20 | 3.4e+05 | 0.60 (0.01) | 0.48 (0.01) | 0.55 (0.01) | 0.44 (0.01) | 0.34 (0.01) | 0.51 (0.01) | 0.58 (0.01) | -0.44 (0.02) | 0.45 (0.01) | 0.57 (0.01) | -0.06 (0.01) | 0.18 (0.01) | -0.03 (0.01) | -0.74 (0.02) |
| normal | 60 | 9.2e+06 | 0.69 (0.02) | 0.60 (0.02) | 0.65 (0.02) | 0.55 (0.02) | 0.52 (0.02) | 0.63 (0.02) | 0.68 (0.02) | 0.05 (0.02) | 0.61 (0.02) | 0.67 (0.02) | 0.18 (0.02) | 0.26 (0.02) | 0.01 (0.02) | -0.61 (0.02) |
| beta22 | 20 | 4.0e+03 | 0.65 (0.01) | 0.48 (0.01) | 0.49 (0.01) | 0.30 (0.02) | 0.60 (0.01) | 0.59 (0.01) | 0.02 (0.02) | 0.60 (0.01) | 0.60 (0.01) | 0.07 (0.02) | 0.60 (0.01) | 0.03 (0.02) | -0.10 (0.01) | -1.01 (0.02) |
| beta22 | 60 | 1.1e+05 | 0.70 (0.02) | 0.60 (0.02) | 0.61 (0.02) | 0.48 (0.02) | 0.68 (0.02) | 0.69 (0.02) | 0.66 (0.02) | 0.68 (0.02) | 0.69 (0.02) | 0.66 (0.02) | 0.68 (0.02) | 0.25 (0.02) | -0.05 (0.02) | -0.85 (0.03) |
| tent | 20 | 4.5e+03 | 0.68 (0.01) | 0.49 (0.01) | 0.50 (0.01) | 0.37 (0.01) | 0.52 (0.01) | 0.66 (0.01) | 0.43 (0.01) | 0.54 (0.01) | 0.66 (0.01) | 0.44 (0.01) | 0.52 (0.01) | 0.08 (0.02) | -0.07 (0.01) | -0.89 (0.02) |
| tent | 60 | 1.2e+05 | 0.73 (0.02) | 0.60 (0.02) | 0.65 (0.02) | 0.53 (0.02) | 0.64 (0.02) | 0.72 (0.02) | 0.73 (0.02) | 0.64 (0.02) | 0.72 (0.02) | 0.73 (0.02) | 0.63 (0.02) | 0.21 (0.02) | -0.02 (0.02) | -0.75 (0.02) |
| bimodal | 20 | 5.4e+04 | 0.61 (0.01) | 0.49 (0.01) | 0.55 (0.01) | 0.45 (0.01) | 0.50 (0.01) | 0.58 (0.01) | 0.57 (0.01) | 0.33 (0.01) | 0.57 (0.01) | 0.57 (0.01) | 0.34 (0.01) | 0.17 (0.01) | -0.02 (0.01) | -0.73 (0.02) |
| bimodal | 60 | 1.4e+06 | 0.68 (0.02) | 0.58 (0.02) | 0.65 (0.02) | 0.56 (0.02) | 0.60 (0.02) | 0.66 (0.02) | 0.67 (0.02) | 0.53 (0.02) | 0.66 (0.02) | 0.67 (0.02) | 0.56 (0.02) | 0.26 (0.02) | -0.01 (0.02) | -0.65 (0.02) |

- **BCV** gets 73 to 87% of the hindsight gain, with nothing to tune. It falls short of 95% mainly because its noise is scaled by $1/\alpha=1/6$.
- **(3) beats it on the line** (90 to 95% of hindsight), and is about equal or a little better on $[0,1]$ (74 to 90%), where pairs lost at the ends push $m$ up. Longer calibrated lag rules get bad there: with 8 lags the gain is negative on Beta(2,2) at $m_0=60$.
- **(4) is the most robust version of the pilot.** At $c=1$ on the normal it gains 0.34 where the spline loses 0.45. At $c=2$ it is within 0.06 of the best rule everywhere except the normal at $m_0=20$ (0.07). It still has $c$.
- The spline with $c=4$ is best on the normal and nearly useless on Beta(2,2) at $m_0=20$. No single $c$ is best.
- LSCV is always worse than the best fixed grid.
- At $m_0=300$ and $1000$ (Beta(2,2)) the gains are: hindsight 0.77 and 0.84, BCV 0.69 and 0.76, (3) 0.74 and 0.81, LSCV $-0.68$ and $-0.61$. Convergence to the limits is slow, as in the repo's tables.

Own-grid splines with knots every $k$ bins (ownk.py, $[0,1]$ only): $k=3$ or 4 gives 0.44 to 0.56 at $m_0=20$ and 0.53 to 0.66 at 60, similar to BCV. $k=8$ is worse.

## 7. Attempts to refute (1)

1. *Blind spot at tiny $m$*: real, needs the guard.
2. *Outside (S)*: BCV cannot see dips of $M$, LSCV can. So BCV is not uniformly better on $H^1$.
3. *Finite $n$*: share 0.73 to 0.87 and not 0.95.
4. *Rounded data*: not studied. Ties shift the counts of neighbouring bins, as for any rule with $h$ near the rounding unit.
5. *Correlations*: the formula for $\rho$ survived a check to three digits.

## 8. What has been proved since

*Paper* means [regular-ranking.md](regular-ranking.md), sections 1 to 12, which an AI agent refereed. All statements assume (S).

| Statement | Lean, on $[0,1]$ | Paper |
|---|---|---|
| The claim of section 1 | [`share_law`](../lean/RegularSecond/Share/Main.lean), for fixed lag weights | Theorem 1 |
| The share of each rule with fixed lags and fixed weights, in probability | [`ranking_unit`](../lean/RegularSecond/Noise/Main.lean) | Theorem 2 |
| (1) has the share $3/\sqrt{10}$ | `ranking_unit` with [`bcv_share`](../lean/RegularSecond/GoalsUnit.lean) | Theorem 2 |
| LSCV has the share $-(1+3r)^{-1/2}$, in expected loss | [`squared_costs`](../lean/RegularSecond/AIC/Squared.lean) | Theorems 2 and 7 |
| Share $1$ for $K_n\to\infty$ slowly | | Theorem 4 |
| Share $1$ for (4) with $\delta\asymp n^{-1/4}$ | | Theorem 5 |

Can another rule with $K$ lags beat $\rho_K$? Theorem 3 of the paper answers this for quadratic rules in the counts. Fixed weights do not: $\rho_K$ is the largest share that they guarantee for every $f$.
A rule that estimates $r$ from the data can do slightly better.

Still open here: an end correction for (3) on $[0,1]$, and a guard that does not call LSCV.

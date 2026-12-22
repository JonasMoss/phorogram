# Referee report on `tail-criterion.md`

Notation as in [tail-criterion.md](../notes/tail-criterion.md). [O], [G], [H], [L] are the notes it cites, now all refereed. I worked through every section by hand. Checks and trust are listed at the end.

## Verdict

**Correct, given the cited notes.** I found no fatal error and no gap in Theorems 1 and 2, Lemmas 1 to 3 or Propositions 3 to 7.
There is one false side remark (issue 1) and one unproved side claim (issue 2), both in section 8. Neither is used elsewhere.
Since [L] has passed its referees, **condition (S) can be dropped from Theorem 2 and Propositions 3 to 7**, with one sentence added (issue 3).

| Result | Verdict |
|---|---|
| Lemma 1, (a) $\iff$ (d) | Correct |
| Lemma 2, constants 8.8 and 8.1 | Correct (issue 5) |
| Lemma 3 | Correct |
| Theorem 1, upper bound | Correct |
| Theorem 1, lower bound, $f$ monotone on its support | Correct (issue 4) |
| Theorem 1, two sides, fixed outer part (2) | Correct (issue 6) |
| Theorem 1, two sides, uniform version (3) | Correct (issue 7) |
| Theorem 1, equivalence with $O_P(n^{2/3})$ | Correct |
| Theorem 2 | Correct. Without (S) by [L] (issue 3) |
| Proposition 3, order without the limit | Correct. It answers the open question of [L] |
| "Which masses decide", example with $2^k$ steps | Correct |
| Proposition 4, limit without (T) | Correct |
| Proposition 5, (T) $\iff J(f)<\infty$, moment condition | Correct |
| Proposition 6, both cases, quantitative form, $\Psi_n\asymp\sum\min(\lambda_k,\lambda_k^{2/3})$ | Correct |
| Proposition 7, log-concave | Correct |
| Table of classes, both examples of index $-1$ | Correct |
| Section 8 | First bullet correct. Second bullet: issues 1 and 2 |

## Issues

| # | Where | Severity | Problem | Repair |
|---|---|---|---|---|
| 1 | Section 8, second bullet | Minor, **false as stated** | "$m^-$ has at most one knot inside each" plateau. Two knots inside one plateau are common: the bins on either side of the pair then cross the jumps, and no free merge is available. In my small program this happens in 46 of 150 samples | "At most one *occupied bin* inside each plateau, hence at most $2k-1$ occupied bins that meet the first $k$ plateaus only" ([step-counts.md](../notes/step-counts.md)). The order $n^{1/a}$ is unaffected |
| 2 | Section 8, second bullet | **Gap**, side claim | $\mathbb E\,m^+\asymp n^{1/2}$ for $a>2$: Theorem 1 gives only the upper bound, since $c\Psi_n-C\sqrt n$ may be negative. step-counts.md treats finitely many steps | Argument below |
| 3 | Theorem 2, (d) $\Rightarrow$ (c) and (b) $\Rightarrow$ (d) | Minor | [L] is stated under (T) for the whole line. Here it is used on $A_R$ while (T) may fail outside | Say that sections 2 to 6 of [L] are local. See below. Then update the status line, sections 1, 4, 7 and 10 |
| 4 | Section 3, item 2 | Minor | The gain from moving the left end to $x_0$ tends to zero for very wide bins. The last sentence, on short overhangs, is not a proof | Do both changes at once: replace $[l,r)$ by $[x_0,x),[x,r)$. The move does not raise $L$, as $\hat p<2p$. The cut then gains an amount bounded below at fixed sample. No case distinction |
| 5 | Lemma 2 | Minor | Stated for an *outer* part of a side, but used in section 4 for $\{0<x-x_0<1/R\}$ near a pole | Allow any interval of a side as root. The convention "oscillation $\infty$" is needed only at an outer end where $f\to0$. A window that leaves the root only increases the oscillation, so the proof is unchanged |
| 6 | (2), "that costs a fixed amount" | Minor | This is an argument about total loss, which is not available if $f\notin L^2$. (2) is also used for densities with a pole | Cut a fixed interval $[p,q]\subset(x_0,R)$ on which $f$ is not constant into $k$ equal bins, by (2) of [G]. Fixed saving against $O_P(1/n)$, whatever $f$ is elsewhere |
| 7 | Uniform version | Minor, wording | (i) If $C_1\log n>n$ there is no $s_0$. (ii) The excluded set must be deterministic | (i) Then $\Psi_n\le n\le C$. (ii) On the right it is $[u,u+C_2\log n/(ns_0))$ with $u$ the right end of $U$. Take the root beyond it |
| 8 | (1), middle member | Minor | For a side with $\Lambda<1$ the $L^2$ norm of its count is about $\sqrt\Lambda$, not $\Lambda$ | The other side contributes at least $c\sqrt n$. Say that the middle member is meant after adding $\sqrt n$ |
| 9 | Section 7, table | Minor | "Have the same $\Psi_n$" (reflected staircase) | "The same order of $\Psi_n$" |
| 10 | Section 5, $2^k$ steps | Minor | The staircase has only the same *order* of shell masses | Enough for the claim made. For a cleaner sentence take identical masses, which is possible |

### Repair of issue 2

Let $[0,a_1)$ be the first plateau. For fixed small $\epsilon$ put $q=a_1-2\epsilon$. If the bin containing $q$ ends before $q+\epsilon$ replace $q$ by its right end. Then

* the part of the bin beyond $q$, if any, has length at least $\epsilon$. Replacing everything on $[0,q)$ by one bin costs at most $\Delta([0,q))^2/q+\Delta(B')^2/|B'|$, with $B'$ that part,
* the bias on $[0,q)$ is zero. So $n\int_0^q(H-f)^2$ is small whenever $\sqrt n\,\Delta$ is uniformly small on the few intervals involved,
* with probability at least $c_f>0$, $\sqrt n\,\Delta$ stays below $\gamma$ up to $a_1$, except for one crossing event at scale $d$ inside $[0,q)$, with $\gamma\ll\sqrt{d\epsilon}$.

Then $u$ starts at zero, has small energy and stays small. The crossing lemma gives $c_f\sqrt n$ robust crossings, and the free knots of section 3, item 1 put them in different bins of a fit with $m^+$ bins.

### Repair of issue 3

$f$ has bounded variation on $A_R$. In [L] choose $G$ in the interior of $A_R$. Lemmas 1 to 4, Proposition 5 and Corollary 6 there use $f$ near $G$ only, for fits that are near-optimal on the whole line. Lemma 7 is used for intervals inside $A_R$, where one or two pieces suffice.
A bin that meets $G$ has length at most $3h$, so its first observation lies in $A_R$. The local envelope gives the bound in every $L^p$.

## The points the author asked about

**1. Free knot at a zero of $A-P_n$ (section 3, item 1). Right.** In the split identity $z=0$ makes both new heights equal to the old one, so $H$ is the same function. Between two robust crossings $A-P_n$ goes from below $-\beta/n$ to above $\beta/n$.
Its jumps go down, so it passes zero continuously, at a point that is not an observation. The crossing observations lie on different sides, so both parts are occupied. The count $m^++1$ at loss below $L_*+\tau$ contradicts the definition of $m^+$ for small $\tau$.

* This uses no property of $f$ at all, not even monotonicity. It holds across cells, levels and both sides at once.
* It does not give a bound for $m^-$. The note says so correctly.
* The rest of [O], sections 4 and 5 survives without strictness. At a jump exactly at the midpoint of a bad cell any value between the one-sided limits serves as $g_{\rm mid}$: one half still has a drop of $1/(2\sqrt\lambda)$. The offset bound needs only $f\ge f_0$ to the left.

**2. Uniform version for two sides. Right.** I recomputed both cuts.

* *First cut.* Let $K$ be the enlarged $M_0$. Then $s_0|K|\le nP(M_0)/n+2\log n/n$ and $P(K)\ge C_1\log n/n$, so $\bar f_K\ge s_0/(1+2/C_1)$. This holds also if $M_0$ is very short and $f$ very large on it. The gain is at least $c\,\bar f_KP(K)$.
  Its own noise is at most $(C/C_1)\bar f_KP(K)$. Each remaining part has $f\le s_0$ and length at least $\log n/(ns_0)$, so it costs at most $Cs_0\log n/n$.
* *Second cut.* $\bar f_B\ge0.45s_0$ and $f\le s_0/4$ on $O$ give $\mu-\bar f_O\ge0.44\mu$. The errors are at most $C\mu/\sqrt{C_1}$ on the left and $Cs_0/\sqrt{C_2}$ on $O$.
* *One end in $M_0$.* A bin that crosses the mode and reaches a right cell outside $U$ either contains $M_0$ or starts in $M_0$. In the second case its values on $[l,x_0)$ are at least $s_0\ge4f(x)$, far above the drop $e^{1/(2\sqrt\lambda)}$ that the test needs.
  The test averages $1/g$ in probability, and its guards run in $nF$ along the whole line. So nothing changes.
  A bin with its *right* end in $M_0$ does not reach right cells at all.
* *Lost part.* (3) is right. If $f$ is unbounded on one side only, $M_0$ lies on that side for large $n$ and the argument still works.

**3. Bins below the support, conditioning (items 2 and 3).** Right with issue 4. On the event the centered increments in the window are $O(\sqrt\lambda)$ and the window has probability at most $\frac14$. So conditioning on $n$ changes the probability by a bounded factor. Given the window, the outside points are iid.
Their drift correction at distance $s\lambda$ is at most $C\gamma s\sqrt\lambda$, and Bernstein's inequality gives the guards. The levels lost cost $C\sqrt n$. Only expectations are added, so no independence between cells is needed.

**4. (b) $\Rightarrow$ (d).** Right. $R\mapsto\limsup_nn^{-2/3}\int_{A_R^c}\rho_n$ is nonincreasing, so one $\delta$ serves all $R$. The constants in (2), in the $L^2$ bound and hence in Paley–Zygmund are absolute. Only $n_0$ and the $o(n^{2/3})$ depend on $R$, and $n\to\infty$ first.
$I(f)<\infty$ is part of (b), so $\kappa I_{A_R^c}+\varepsilon<c\delta/2$ for large $R$. The fit with $m^+$ bins is also near-optimal, so its count on $A_R$ has the local limit.

**5. Domination in Lemma 1.** Right. With $h_n<c_0=1/(4R)$ the windows stay at distance at least $3/(4R)$ from a pole, where $|df|$ is finite. $nh(2hM)^2\ge f$ gives $h_n^3\ge f/(4nM^2)$. $M$ in weak $L^1$ gives $M^{1/3}\in L^1(A_R)$.

## Other steps, rederived

* **Proposition 3.** Far out $f(4x)\le0.6f(x)$, and $r\ge7x$ puts half of $[x,r)$ beyond $4x$. The mass of $(x,7x)$ is $O(p_j)$, so $j\ge Bn^{2/3}$ passes the test of [H]. The region has length $\asymp B^{-1/2}n^{2/3}$ in $nF$ and leaves every fixed interval.
  The limit on $[0,R]$ and this extra $c\,n^{2/3}$ add. This works for $m^-$ and with probability tending to one.
* **Proposition 4.** On the plateaus $\sum_j\min(\lambda_j,\sqrt{\lambda_j})=o(n^{2/3})$ because $N(\varepsilon)=o(\varepsilon^{-2/3})$. Drops and slopes add $n^{2/3}b_j$ with $\sum b_j<\infty$. So (d) holds, while $\sum p_j^{2/3}\asymp\sum1/(j\log j)=\infty$.
* **Proposition 5.** (T) $\Rightarrow$ shells uses only $\sup_Sf$, for an arbitrary countable partition. A piece that reaches a pole has $w=\infty$ and is excluded, a piece across the mode is harmless. Jumps play no role: $w_j\le2P(D_j)$ needs only monotonicity.
  At most three $D_j$ longer than $\ell/2$ meet an interval of length $\ell$: two of them inside it would have total length above $\frac32\ell$.
* **Proposition 6(ii).** $6.35\cdot\frac43=8.47\le8.6$. The formula for $\Psi_n$ follows from $\operatorname{osc}\ge sh$ for windows that do not cover $S_k$, with the same absorption.
* **Proposition 7.** Two sides give at most $4.3\cdot2^{1/3}=5.4$, so 9 can be replaced by 5.5.
* **Index $-1$.** With $\log k$ steps per shell: shells with $\lambda_k\ge\log^3k$ give $n^{2/3}O(1/\log n)$, those between 1 and $\log^3k$ give $n^{2/3}O(\log\log n/\log n)$, the rest $n^{2/3}O(1/\log n)$, as claimed.

## Simple densities against the equivalences

| Density | $J(f)$ | $I(f)$ | $\Psi_n$ | Agrees |
|---|---|---|---|---|
| Uniform | finite | 0 | $\sqrt n$ | yes, limit 0 |
| Triangle, exponential, Pareto | finite | finite | $n^{2/3}$ | yes |
| $x^{-1/2}$ on $(0,1)$ | finite | finite | $n^{2/3}$ | yes |
| $1/(x\log^px)$ (convex tail), $p\le\frac32$ | $\infty$ | $\infty$ | $n^{1/p}$, or $n^{2/3}\log n$ at $p=\frac32$ | yes, as in [H] |
| same, $p>\frac32$ | finite | finite | $n^{2/3}$ | yes |
| $1/(x\log^p(1/x))$ at a pole (convex) | finite iff $p>\frac32$ | the same | the same orders | yes |
| Convex, piecewise linear, very uneven vertices | | | | $\sum p_k^{2/3}\le1.29\,I(f)$ in all cases tried |

## Numerical checks (own programs, one thread)

* **Lemma 2** on 9 named and 8 random step densities, $n=30,1000,30000$: largest ratios 2.23 (allowed 8.8) and 1.27 (allowed 8.1).
* **Lemma 1:** at $n=30000$, $n^{-2/3}\Psi_n=1.886$ for the exponential (limit 1.890) and 1.496 for the triangle (limit 1.500).
* **Convex shells:** 17686 random convex piecewise linear densities, largest $\sum p_k^{2/3}/I(f)=1.283$ (allowed 8.6).
* **Issue 1:** three equal steps of heights 0.55, 0.30, 0.15, $n=40$, knots at jumps and at either side of observations: 46 of 150 fits with fewest bins have two knots strictly inside the middle plateau, none has three.
* The value $I(f)=0.0116$ in section 9 is right.

## Verified and taken on trust

**Verified by hand:** all proofs in sections 2 to 7, in particular the places above, and that the cited statements of [O], [G], [H], [L], count-almost-sure.md and the referee reports say what is used.

**On trust:** the tube and crossing lemmas of the draft. The leaf envelopes with twelfth moments ([O], section 2) and the local event and comparison of [O], sections 4 and 5, except where the note changes them. Proposition 7 of [G]. The proofs of [L], of which I checked only that they are local.
The lower bound of [lower-bound-referee.md](lower-bound-referee.md). The simulation table of section 9, which I did not rerun.

**Not written out in full:** the repair of issue 2, which is a sketch.

# Second pass

Scope: the arguments that are new after the report above. I rederived each one. **All are correct, and every numbered issue above is settled.** One sentence is missing (item 2, minor).

| # | Item | Verdict |
|---|---|---|
| 1 | Section 8, Lemma 4, any density with one flat piece has $\mathbb E\,m^+\ge c_f\sqrt n$ | Correct. This is now a full proof, and more general than my sketch |
| 2 | Section 4, (4), [L] used on $A_R$ without (S) | Correct. Add the case $I_{A_R}(f)=0$ |
| 3 | (d) $\Rightarrow$ (c), almost surely and in $L^p$ | Correct |
| 4 | $\liminf m^-/n^{2/3}\ge\kappa I(f)$ almost surely, also for $I(f)=\infty$ | Correct |
| 5 | Section 3, item 2, move and cut in one step | Correct |
| 6 | Section 3, before (2), fixed interval cut out | Correct |
| 7 | Proposition 3, summable failure, almost sure shift | Correct |
| 8 | Propositions 4, 6, 7, almost surely and in $L^p$ | Correct |
| 9 | Section 8, $m^-\le2k+1$ plus observations beyond plateau $k$ | Correct |

**1. Lemma 4.**

* *Event.* Let $q_W=P(W)\le\frac14$ and let $W$ hold $k$ points. Left of $W$, $\Delta$ is $\frac{n-k}n$ times the outside empirical error plus $(q_W-\frac kn)$ times a number in $[0,1]$. Right of $W$ it is the same with another number in $[0,1]$. So $\sqrt n|\Delta|\le\gamma/2$ there. The tube has positive probability uniformly, since $F$ is continuous.
* *Replacement.* If $p$ is not a knot, there is no knot in $[\alpha+\epsilon,\alpha+2\epsilon]$, so $p-l\ge\epsilon$, and the same at $q$. This also covers one bin around both $p$ and $q$. All ends $l,p,q$ and the right end lie outside $W$. The display follows, also for $f\notin L^2$.
* *Offset, short bins.* $(p-l)|H_0-\bar f|\le\sqrt{p-l}\,(C_f\gamma^2/n)^{1/2}$, bounded by $C_f\gamma/\sqrt n$ for $p-l\le4/\varphi$. Right.
* *Offset, very long bins.* $\bar f_{[l,p)}\le1/(p-l)\le\varphi/4$. The second term of the display gives $|H_0-\bar f|\to0$, so $H_0\le\varphi/2$. On $[p,\min(r,q))$ the loss is then at least $\varphi^2/4$ per unit length, so this interval has length $O_f(\gamma^2/n)$.
  Since $q-p$ is fixed, $r<q$ and $r<p+\epsilon\le\min W$. $r$ is a knot outside $W$, so $|v(r)|\le\gamma$. The case $l=-\infty$, $H_0=0$ is the same. **This closes the case my sketch did not have.**
* *Order of constants.* $C_f$ does not involve $\gamma$. First $\epsilon,d$, then $C_f$, then $\gamma$ from the crossing lemma, then $n$ large. No circle.
* *Crossings.* $Z-u=\sqrt n(P_n-A)$ after the common shift at $\min W$, so robust crossings are those of section 3, item 1, which puts them in different bins of a fit with $m^+$ bins.
* *Consequence.* $\mathbb E\,m^+\asymp\sqrt n$ for $a>2$ is proved, since $\Psi_n\le C_f\sqrt n$. Issue 2 is closed.

**2. Statement (4).** I checked each of sections 2 to 6 of [L] in its present form for a use of $f$ or of the fit outside a neighbourhood of $G$. There are three: the noise of long remaining parts (Lemma 1, only $\sup|P_n-F|$), Lemma 7 on the complement (here only $A_R\setminus V_h$), and the tolerances (countably many lists).
The lower bound counts bins that meet $G$. They are shorter than $3h$, so their first observations lie in $A_R$. The bound on $\Pr(m_{A_R}>Cn^{2/3})$ is Lemma 7 with $R$ replaced by $A_R$.

* *Missing sentence (minor).* If $I_{A_R}(f)=0$, no $G$ exists. Then Lemma 7 on $A_R$ alone gives the limit 0. This occurs for all step densities, so it should be said.

**3. (d) $\Rightarrow$ (c).** There are at most four roots. With Rosenthal's inequality the centered $p$-th moment of $Y$ is at most $C_pn^{p/2}$. So the failure probability is $C_{p,\varepsilon}\,n^{p/2-2p/3}\sqrt n=C_{p,\varepsilon}\,n^{1/2-p/6}$, summable for $p>9$. The centering is the Poisson mean, bounded by $C\int_{A_R^c}\rho_n+C\sqrt n$. Only $R\in\mathbb N$ and rational $\varepsilon$ occur, so there is one null set.
The same tail bound gives bounded $L^p$ norms for $Y/n^{2/3}$ under the sample law, and almost sure convergence becomes $L^p$ convergence.

**4. Lower bound without (d).** From (4), as $I_{A_R}\uparrow I(f)\le\infty$. Unimodal $f$ has bounded variation on every $A_R$, so nothing else is needed.

**5. Move and cut.** $\int_B(H^2-2Hf)=\hat p(\hat p-2p)/w$ is nondecreasing in $w$ for $\hat p\le2p$. Then $D(2d-D)\ge\frac34d^2$ and $\frac{ab}{a+b}\ge\frac12\min(a,b)$ give a gain of at least $\frac38\min(a,b)d^2$, more than the stated $\frac14$. $a=x-x_0$ is fixed, $b$ is bounded below, and $d\ge c\mu_l/\sqrt\lambda$ with $\mu_l$ fixed. So the gain is bounded below for all $l<x_0$ and all $r$.

**6. Fixed interval.** The display bounds the change of $L$ for every height of the old bin. The remaining parts are longer than $p-x_0$ and $R-q$. $f$ is bounded and not constant on $[p,q]$, so $k$ is a fixed number. The Dvoretzky–Kiefer–Wolfowitz inequality gives $1-O(e^{-c_fn})$.

**7. Proposition 3.** For the sample the failure probability is at most $C\sqrt n\,\{\log n\,e^{-cn^{2/3}/\log n}+n^{2/3}n^{-cA}\}+O(e^{-c_fn})$, summable for large $A$. $c$ depends on $B$ only, and the region leaves $[0,R]$ for each $R$. Together with (4) this gives the almost sure statement with $m^-$. The step version follows without (4).

**8. Propositions 4, 6, 7.** These are (T) $\Rightarrow$ (d) $\Rightarrow$ (c), and item 4 for $I(f)=\infty$. In Proposition 6 the order forces $I(f)<\infty$ by Fatou's lemma. The constant 5.5 is right ($4.29\cdot2^{1/3}=5.40$).

**9. $m^-\le2k+1$.** A bin that meets the first $k$ plateaus and lies in none of them has one of the $k+1$ end points in its interior, and each end point is inside at most one bin. Every remaining occupied bin holds an observation beyond plateau $k$. Their expected number is $\asymp nk^{1-a}=n^{1/a}$. Merging inside plateaus does not raise the loss and never increases the number of occupied bins, so it may be applied to a fit with $m^-$ bins.

**Numerical check of Lemma 4** (restricted knots plus free knots, own program). Flat piece of mass 0.3 between two linear shoulders of length 20. Mean number of bins with first observation in the flat piece, divided by $\sqrt n$: 0.66, 0.62, 0.63, 0.63 at $n=50,100,200,400$ with 60, 40, 20, 10 samples. For a pure uniform piece of this mass the birthday law gives $\sqrt{0.3\,\pi/2}=0.69$. (Four samples at $n=800$ gave 0.95, too few to mean much.)

**On trust in this pass:** the crossing lemma of the draft, the proofs of [L] apart from locality, and the envelope moments (1.1) of [L] for general $p$.

# Referee report A: small regions add little to the variance, sections 1 to 5 and 8

*Referee report by an AI agent.*

Object: [tame-variance-soft.md](../notes/tame-variance-soft.md), sections 1 to 5 and 8, with (Q1), (Q2) against the Lean statements, and the use for `ArmSmall` in [RestInterface.lean](../lean/TameBins/RestInterface.lean). Sections 6 and 7 are read by another referee.

## Verdict

**Correct after repairs.** Theorem A and the Corollary (in the form of the note, for the Poisson model) hold. Lemma 3 and Lemma 4 are correct as written, with absolute constants. One step has a gap as written: the use of (Q1) in Lemma 5 (finding 1). It has a short repair, and the tool for it is in Lean. Three other places need more than the text says before they go to Lean (findings 2 to 4).

**Fixed $n$.** Theorem A gives the corrected `SmallArm`, with $O=U$ and $Y=\sum X_i$, for every arm that is not critical. The note does not say how. The proof is in section 2 below and is short.

## 1. Findings

### Moderate

**1. Lemma 5: (Q1) is used for a problem that it does not cover.** The proof takes knots $\kappa_1\in E_1$, $\kappa_3\in E_3$ of a best histogram $P$ and says that $P$ is best "for the problem there", so that it has the cut in $E_2$. But (Q1), in Lean `CutIn` and `Splits`, is a statement on intervals $[a,b)$ whose two ends have their *left* counts (`WinMin` has `σ a = false`, `σ b = false`). The knots of $P$ are mostly at observations, and may have the right count. For such ends one only gets the limit $a\downarrow\kappa_1$. In the limit the best histograms on $[a,b)$ converge to *one* best histogram with the knot $\tau$. A second one without $\tau$ and with the same cost is not excluded by the statement of (Q1). The sentence "between $\tau_1$ and $\tau_2$ all best histograms may be exchanged" is then not available for $P$ itself.

*Repair.* One shared knot of *some* best histogram is enough.

* By `best_with_cut` ([GapShared.lean](../lean/TameBins/GapShared.lean)) there is a best histogram $P'$ that agrees with $P$ outside of $(\kappa_1,\kappa_3)$ and $(\kappa_3',\kappa_1')$ and has the knots $\tau_1,\tau_2$ with left counts.
* Let $P$ have the least number of bins, let $M=M(E_1\cup E_2\cup E_3)+M(E_1'\cup E_2'\cup E_3')$, and let $m_0=m([\tau_1,\tau_2])$.
* *Upper bound.* Replace the part of $P'$ between $\tau_1$ and $\tau_2$ by a best one with $m_0$ bins. The result is best on $I$, so it has at least as many bins as $P$. Both agree outside of $(\kappa_1,\kappa_1')$. So $N_P(Z)\le m_0+2M$.
* *Lower bound.* The part of $P'$ between $\tau_1$ and $\tau_2$ has at least $m_0$ bins, and it agrees with $P$ between $\kappa_3$ and $\kappa_3'$. So $N_P(Z)\ge m_0-M$.
* The same holds for $m(Z)$, and for the greatest count with the signs reversed. So $|N_P(Z)-m(Z)|\le4M$ on $S_Z$.

The bound changes from the count in $4H$ units to the count in $6H$ units, with another constant. Nothing else changes. This needs no curvature and no uniqueness of the best histogram. (The other way is `cut_shared`. It needs `Common`, `Curved` and `Calm`, and is not necessary here.) In Lemma 1 the ends of all intervals are fixed and have left counts, so there is no problem.

**2. (Q1): the affine map as written does not satisfy the hypotheses of `exists_local_cuts`.** With $n'=\lfloor n\varphi^2/s\rfloor$ the image of $Z$ can have a length up to $\frac32$. Two things go wrong.

* The remedy "divide $Z$ into zones first" gives cuts only for intervals $I'$ in one part. Lemma 1 needs them for all unions of blocks in $Z$. (One could take the parts as zones of their own in section 5, but the text does not.)
* `KinkedAt` is a condition on *every* bin in $[0,1]$ that meets $U$, so the continuation must be steep too. `exists_fill` gives this only if the value at the end is within $\frac h4$ of the mean $\mu$ of the rest, with $2h<\mu$. For a value $\frac14$ and $\mu\approx1$ this is impossible.

*Repair: one more constant.* Let $a_0$ be the value of $f$ at the right end of $Z$. Take $A=384$, $n'=\lfloor A\,na_0^2/s\rfloor$, $\sigma=na_0/n'$, $g=f/a_0$. Then $\frac14\le g\le4$, $g=1$ at the end, the slopes are in $[\frac A2,8A]$, and the length of the image is at most $\frac6A=\frac1{64}$. The mean of the rest is in $[0.93,1.02]$, and `exists_fill` with $h=\frac14$ gives one steep continuation with values between $0.4$ and $1.6$. Whole zones are covered, $n'\asymp N^{3/2}$, and $n'^{-1/3}$ is still of the order of the image of $\ell$. The blocks have lengths between $b$ and $2b$ in units of $n'^{-1/3}$. In units of $\ell$ this is $b\ell$ to $2b\ell$ up to a bounded factor that depends on $Z$. The text ignores this factor, which does no harm, since one is free to choose the blocks.

**3. (Q2): `envelope_at` does not give the count of a histogram with first and last knot anywhere in $J$.** The Lean statement asks for $c-a\ge b/T$. The note sees this at the end of section 10, but the first remedy there ("extend the interval between its first and last knot in $J$") does not work: a best histogram on $[a,c]$ is in general not a part of a best histogram on a longer interval. The second one ("repeat the proof for short intervals") does. A way that uses `envelope_at` as a black box:

* Let $\nu=nP(J)$. For $j\ge0$ cover $J$ by $2^{j+1}$ overlapping windows of length $2^{1-j}|J|$, such that each $[a,c]\subset J$ with $2^{-j-1}|J|\le c-a\le2^{-j}|J|$ lies in one of them. Apply `envelope_at` to each window in its own units. This is possible with the same constants as long as the window has at least $\nu_0$ expected observations, since the relative slope only gets smaller. The bound has an $L^p$ norm of at most $C_p\sqrt{\nu2^{-j}}$.
* For shorter intervals count the observations in windows with at most $C\nu_0$ expected ones.
* The maximum $Y$ of all these bounds has $\mathbb EY^p\le C_p\sum_j2^{j}(\nu2^{-j})^{p/2}+C_p\nu\le C_p\nu^{p/2}$ for every $p>2$.

This is the claim of (Q2). For a part of a longer histogram add 2 for the bins that cross the ends of $J$. I expect 150 to 250 lines more than step 5 of the plan says. The marked ends of finding 1 are harmless here, since only an upper bound for *all* best histograms is needed, and the count is unchanged under small shifts. But the shifted histogram is only near-best, so prove the envelope for near-best ones or for marked ends.

**4. Section 8, item 2 (fixed $n$).** The sketch "a shared knot in a window cuts the line into two parts" needs a window, so it does not cover densities with $f'=0$ almost everywhere. With the corrected interface it is not needed. Use section 2 below for the arms.

### Minor

5. *Lemma 5, places outside of all knots.* In `IsHist` and `IsCore` the first knot may lie to the right of $E_1$. Then no bin contains $E_1$, and there is no knot in it. This happens only if $E_1$ has no observation. The event of Lemma 3 excludes it: with $c=0$ all four pieces have cost 0, and the cuts would have to gain. In Lean treat the outside as an empty bin.
6. *Observations.* "No best histogram has a bin over $E$" includes empty bins, and the proof covers them without a change (same reason as in 5).
7. *Lemma 3, infinite bins.* If $J=[p_3,\infty)$ then $W^2/h=0$, $F=0$, and the bound for $\beta$ holds with $\frac{h_jh_k}{h_j+h_k}=h_j$. So nothing has to be shown. Say so. One sentence for "limit" is not enough for Lean.
8. *Lemma 3 for near-best histograms.* The cuts gain at least $(\frac1{128}-\frac4{1000})\max_k\Theta(F_k)\ge\frac{\mathcal H}{300}$, a number that is the same for all bins and all samples. So no $\tau$-near histogram with $n^2\tau<\frac{\mathcal H}{300}$ has a bin over $E$. For Lemma 4 with $\frac12\Phi$ on both sides the gain is at least $\frac34\cdot\frac{|E|}4\bigl(\frac{\Phi_0}{x_0}\bigr)^2$, also a fixed number. No random tolerance is needed for either lemma.
9. *Number of zones.* $\sum X_i$ is a finite sum: a good zone has $nP(Z)\ge\frac{K_0^3}4$, so there are at most $4n/K_0^3$ of them. The flat and bad parts are infinitely many. In Lean stop at a shell beyond which less than one observation is expected, and count the observations there.
10. *`inside` and $N_P$.* `inside I s` counts bins with both ends in $I$, and $N_P(U)$ bins with first observation in $U$. They differ by at most 2, plus 1 for an infinite end bin.
11. *Theorem A, the constant.* $C$ is absolute, but $K_0$ and $1/c$ are very large. With the constant $\vartheta_0=\frac1{1000}$ the events of Lemma 3 are likely only for $H^3$ of the order $10^4$ or more. In simulations the statement itself holds much earlier (section 4).

## 2. `ArmSmall`

**The first form of `SmallArm`, with $E$ a function of the data in $O$, is false.** I found this independently of section 12 of [tame-cuts.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/tame-cuts.md). For $O=U$ there is a short proof. Let $D=[0,1]$, $f=1+\epsilon(x-\frac12)$, and let $U$ have mass of $f$ on both sides. Keep the data in $U$, and move $x_0n$ observations from the right of $U$ to the left. The histogram with the single bin $[0,1]$ has the cost $-n^2$. A histogram with a knot $\kappa\in U$ has $|W(0,\kappa)|\approx x_0n$, so by Cauchy and Schwarz it costs at least
$$
W(0,\kappa)^2\Bigl(\frac1\kappa+\frac1{1-\kappa}\Bigr)-n^2\int f^2\ \ge\ 4x_0^2n^2(1-o(1))-n^2\Bigl(1+\frac{\epsilon^2}{12}\Bigr).
$$
For $x_0>\frac\epsilon6$ no best histogram has a knot in $U$. In a run with $n=4000$, $\epsilon=\frac12$, $x_0=\frac15$, $U=[0.5,0.6]$ there were 6, 3, 1, 7 bins in $U$, and 0 in all four cases after the move.

**(1) Theorem A and Lemma 3 survive this example.** They do not say that the data outside of $U$ do not matter. They say that $f$ outside of $U$ does not matter, for data that are drawn from $f$. The two are used correctly:

* *A cluster that $f$ does not explain* is a large value of $|W(l,p_1)|$ for some $l$. The proof bounds the probability that $W(l,p_1)^2>\vartheta_0h\,\Theta(F)$ for *some* $l$, at any distance. The event that a cluster pulls a bin over $E$ is a part of it.
* *A cluster that $f$ explains* (a spike of $f$ next to $E$, with any mass) makes $F$ large on the left piece. Then $\beta\ge\frac{|E|}{11}F^2$ grows as fast as the allowed noise $\vartheta_0h|E|F^2$. This is the case $j\ge3$.
* *Constants.* $\varphi$, $s$, $|E|$ and $n$ enter only through $H$, $N\ge H^2$ and the number of dyadic lengths $h$ with $\frac14 2^{m+j}HN\le n$. This number is the logarithm. So $C$ and $c$ are absolute.

**(2) The error can be transferred to fixed $n$, all of it.** Let $P(U)\le\frac12$. For an event or a nonnegative statistic of the data in a set of probability at most $\frac12$, the mean for exactly $n$ observations is at most $C$ times the Poisson mean, by `transfer_window` ([NormalGrid.lean](../lean/TameBins/NormalGrid.lean)). ($C=1.65$ for all $n\le60$ and $n=200,1000,5000$, computed.) The error of Theorem A is
$$
E=\sum_{\text{flat, bad}}M(Y)+\sum_{Z\text{ good}}\bigl(4M(\text{ends of }Z)+M(Z)\mathbf 1_{S_Z^c}\bigr)+3 .
$$

* All $M(\cdot)$ are functions of the data in $U$.
* "No cut in the row" may be read for intervals $I'\subset Z$ only. Then it is an event of the data in $Z$.
* The two inner pieces of Lemma 3 use the data in $E$.
* *Only the two outer pieces of Lemma 3 use more:* $W(l,p_1)$ for all $l$, and $W(p_3,r)$ for all $r$. Their sets can have a probability near 1, for example at an infinite end.

*The outer pieces.* Let $\mu$ be a median of $f$, and let $J=[l,p_1)$ be in the class $(m,j)$ of the proof, with the bounds $x$ for the noise and $v$ for the time.

* If $\mu\notin(l,p_1)$, the variable $W(l,p_1)$ is a function of the data on one side of $\mu$.
* Otherwise $W(l,p_1)=W(l,\mu)+W(\mu,p_1)$, and one of the two is at least $\frac x2$ in absolute value. Both have a time of at most $v$. The first depends on the data left of $\mu$, the second on the data right of $\mu$.

So the bad event for the class is contained in at most three events, each for data of probability at most $\frac12$, and each with a Poisson probability of at most $2\exp(-\frac14\min(\frac{x^2}{4v},\frac x2))$. The sum over $m,j$ is the one in the note. Hence

> **Lemma 3 holds for exactly $n$ observations too, with other absolute constants.**

Now $\|M(Z)\mathbf 1_{S_Z^c}\|_2\le\|M(Z)\|_3\Pr(S_Z^c)^{1/6}$ holds for fixed $n$ with both factors transferred, and section 5 goes through word for word. For $P(U)\le\frac12$
$$
\bigl\|N_P(U)-\textstyle\sum X_i\bigr\|_{L^2(\text{exactly }n)}\le C\sqrt n\,\Lambda(U)+3 .
$$
So $O=U$, $Y=\sum X_i$, and this error give the corrected `SmallArm` with $\delta=C(P(U)+\Lambda(U)^2)+o(1)$, which is as small as one likes for a short arm.

*What this does not use.* No Poisson probability has to be small against a power of $n$. This matters, because $\Pr(S_Z^c)$ is not small for a zone with $K$ near $K_0$, however large $n$ is. A transfer with the factor $\sqrt n$ would fail. The proof of Proposition 3 in tame-cuts.md also separates the far guards, with the inequality of Dvoretzky, Kiefer and Wolfowitz. Cutting at the median does the same without a case for large distances. I did not referee tame-cuts.md.

*Lemma 4 at fixed $n$* can be treated in the same way: $|W(l,p)|\ge\frac12\Phi(l)$ is divided at $\mu$, with $\frac14\Phi$ for each part. It is not needed for Theorem A.

*Critical arms.* For the count $m(\bar U)$ of Theorem B one can take $Y=m(\bar U)$, a function of the data in $\bar U$. Only the error $N_P(U)-m(\bar U)$ has to be transferred. I did not check this.

## 3. What I checked

**Section 2.** (2.1) and the form for two pieces. (2.2) and (2.3) from the martingale, with left and right counts. $\mathcal H=H^3n\varphi$, $ns\ell^2=\sqrt N$, $s\ell/\varphi=N^{-1/2}$, $K\le\sqrt N$. The scaling $nf=n'\sigma g$ and $\frac{n\varphi^2}s=N^{3/2}$. Lemma 2 with its constant 2. Lemma 1: the bound for $\Delta(y)$ (the factor 2 is not needed), Hölder, $KN\le4nP(Z)$. The Lean statements `exists_local_cuts`, `KinkedAt`, `Bounds`, `IsBlock`, `CutIn`, `Splits`, `envelope_at`, `exists_fill`, `Zoomed`. The order of the quantifiers in `exists_local_cuts` is right: $b,C,c$, then $n_0$, then all densities of the class. In `envelope_at` the constant is explicit, and $1\le lo\cdot b\,T^2$ means at least a fixed number of expected observations. Below that number count observations, as the note does.

**Lemma 3.** Every inequality, in these cases:

| Case | Result |
|---|---|
| Both ends of the bin far away | Correct, the maximum over $k$ in $\Theta$ covers it |
| Infinite bins, on one side or both | Correct, see finding 7 |
| Empty bins | Correct, see finding 6 |
| Limits of histograms, left and right counts at $l,r$ | Correct, the suprema include both |
| All best histograms on all intervals at once | Correct, one event for the four families $J$ |
| $f$ zero, or with a spike, or not bounded outside of $E$ | Correct |

The constants: $\beta\ge\frac{\mathcal H}{128}$, $\frac{49}{512}>\frac1{11}$, $\frac4{1000}<\frac1{128}$. The sum over $m$ beyond $\log_2\frac n{HN}$ converges because of the second factor of $\frac{x^2}v$.

**Lemma 4.** (3.1), convexity of $\Phi$, $\Phi_0\ge\frac{H^2\sqrt N}8$, $\mu\Phi_0/4\ge\frac{H^3}{640}$, bins of infinite length. The logarithm does disappear.

**Section 5.** The sets are intervals. $K_k\le2^{\frac23(k-1)}$, so good zones do not exist for small $k$. The $X_i$ are functions of the data in disjoint sets and so independent. The four sums over $k$. $G$ is increasing and $G(p/2)\le0.78\,G(p)$, so the sum over $\varphi$ is geometric. Parts with few or no expected observations: $\sqrt{\mu+\mu^2}\le\sqrt{5\mu}$ leaves no additive constant, so infinitely many shells are allowed. Least and greatest count: the exchange between two shared knots works for both. The paragraph on windows, with $H=n^{1/24}$.

**Ends of `Shape` densities.** On a curved piece $f'$ is continuous and monotone without a zero, so every short one-sided neighbourhood is an arm.

| End | Result |
|---|---|
| Zeros and critical points of any order, also infinite | $\hat p(T)\le CT$, $\Lambda\to0$ |
| Jumps, infinite slopes, a flat piece on the other side | The same. Only one side is used |
| $\theta\to0$ with $f\to\infty$ (logarithmic pole) | $f\le Ct^{-L'}$ with any $L'\in(0,1)$, $\Lambda\to0$ |
| $\theta\to1$ with $f\to0$ at a point (simple zero) | Bounded case, not critical |
| Infinite end, $1<L\le\infty$ | $\Lambda\to0$ |
| Pole or infinite end with $L=1$ | Critical, $\theta\in[\frac78,\frac98]$ on a short arm |

$L\le1$ at a pole and $L\ge1$ at an infinite end follow from integrability. The two sides of a regular interior point are arms as well.

**The Corollary and `RestSmall`.** The windows satisfy `IsWindow`, carry all but $\varepsilon$ of `slopeMass`, and are chosen before $n$. The number of arms depends on $f$ only. With the three interfaces `ArmSmall`, `WindowClose`, `FlatClose` the Corollary covers the first (ends that are not critical, by section 2) and the second (the paragraph on windows, again with Lemma 3 at fixed $n$). `FlatClose` is not covered, as the note says.

## 4. Numerical checks

Scripts `det.py`, `dp.cpp`, `more.py`, `lem3.py`, a few seconds each. They prove nothing.

| Check | Result |
|---|---|
| Lemma 3, gain at the largest allowed noise, 64,449 random configurations | No violation. Least $\beta/\max\Theta=0.018$, needed $0.0078$ |
| (2.2) and (2.3), 5000 samples for each of 8 settings | Frequencies below the bounds by a factor of 3 or more |
| Lemma 4, identity for $\lvert F_1-F_2\rvert$ and growth of $\Phi$, 4000 random monotone $f$ | No violation |
| Exact programme with a spike, a hole and a jump next to $E$, $H^3$ from 4 to 67, 100 samples each | A knot in $E$ in all 500 samples |
| Noise event for all $l$ at once, $f$ flat, with a spike, or empty on the left, $\vartheta_0=0.02$ | Failure falls from between 0.16 and 1 at $H^3=50$ to $0.004$ or less at $H^3=3200$ |

The programme uses knots at observations only.

## 5. Not checked

* Sections 6 and 7, Theorem B, section 9, and the estimates of lines in section 10.
* The proofs of (Q1) and (Q2) in the older notes and in Lean. I read statements, and the proofs of `Splits`, `Ready.splits` and `envelope_at` in part. I built nothing.
* Item 1 of section 8 (flat intervals) and [V, Lemma 10].
* tame-cuts.md, apart from its section 12.

## 6. What can go to Lean now

| Item | State |
|---|---|
| (2.1), (2.2), (2.3) | Ready |
| Lemma 3 | Ready. Prove it for near-best histograms (finding 8), and for exactly $n$ observations with the cut at the median (section 2) |
| Lemma 4 | Ready. Needed for critical ends only |
| Lemma 2, $G$, $\Lambda(U)\to0$ for `Shape` | Ready |
| Zone as a member of one class | Ready with the map of finding 2 |
| Lemma 1 | Ready after that. It needs (Q2) for cells only |
| (Q2) for arbitrary first and last knots | Needs finding 3 first |
| Lemma 5 | Ready with the repair of finding 1 and `best_with_cut` |
| Theorem A | State it at once for exactly $n$ observations, as in section 2 |

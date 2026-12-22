# Report I: main theorem for three intervals, section 11, Theorem F

Read: limit-law.md (LL) section 1 (main theorem) and section 11, with OR = one-rule.md, A = attainment.md, PT = pilot-tail-upper.md, LL sections 3 to 10, and Theorem F in theorems.md. I take the refereed parts of these notes as given.

**Verdict.** No fatal error. All statements of the main theorem are true. Section 11 has one gap (the mirrored points in the tail), the main theorem has one uncovered case (half-line, $nb^3$ bounded without a limit, almost surely), and Theorem F has one sentence that claims more than is proved. All three have short repairs, given below.

| # | Where | Class |
|---|---|---|
| I1 | Section 11, tail: "at most $Ce^{-cR^2/b^2}$" is not enough if $b\to0$ slowly | **gap**, repaired below |
| I2 | $[0,\infty)$, $nb^3$ bounded but not convergent: "almost surely" is proved nowhere, in part 1 and in part 2 | **gap**, repaired below |
| I3 | Theorem F: "Other boundary corrections do not change the law", without a condition | **gap** (overclaim), repaired below |
| I4 | Section 11: $\|g-f\|_2\to0$ without proof, mode and region. $\int\lvert f'\rvert<\infty$, tolerance and uniformity not mentioned | minor |
| I5 | Main theorem and F: partitions of $I$ and the integral over $I$ are not stated | minor |
| I6 | Theorem F leaves out the almost sure clause and the mode of the contents | minor |
| I7 | "The oracle's count" on $[0,\infty)$ rests on a remark in theorems.md that is not refereed | minor |

## 1. Section 11, step by step

Setting: $g(y)=\frac1n\sum_i\{\varphi_b(y-X_i)+\varphi_b(y+X_i)\}$ on $[0,\infty)$, $\int_0^\infty g=1$, $\mathbb Eg=\varphi_b*\tilde f$, $\tilde f\in H^1(\mathbb R)$ with total mass 2. $f$ is never uniform here.

* **(P), (D) on $[0,R]$. Correct.** $\tilde f'\in L^2(\mathbb R)$ is odd and may jump at $0$. That does no harm: $r_n=|\varphi_b*\tilde f'-f'|$ is deterministic, and $\int_0^Rr_n\le\sqrt R\,\|r_n\|_2\to0$. Noise: $\mathbb E\nu(y)^2\le C\|f\|_\infty/(nb^3)$, with a factor 2 for the images. (8.1) of A holds on $[0,R]$ with constant $C_R$. One observation changes $\Theta$ by at most $C/(nb)$, since $y+x\ge|y-x|$. The Bousquet bound has the same $\sigma^2\le C\|f\|_\infty b^{-2}$ and $U\le Cb^{-3/2}$. The probabilities are at most $\exp(-cn^{1/3})$, so both conditions hold almost surely for all integers $R$.
* **Lemma 1 of A. Correct, but it needs a global norm.** The bin that is cut may be long or unbounded, so $\|g-f\|_{L^2(0,\infty)}\to0$ almost surely is needed, not only on $[0,R]$. OR, Proposition 5(c), is stated for $\mathbb R$ and $[0,1]$ only. The argument in A, Theorem 4(a), works: bias $\|\varphi_b*\tilde f-\tilde f\|_2\to0$, noise in mean at most $C(nb)^{-1/2}$, McDiarmid with increments $C/(n\sqrt b)$. (I4)
* **Lemmas 2 to 5, Proposition 6, Corollary 7, the lower half of section 6. Local. Correct.** $G$ and $V_0$ are compact in $(0,\infty)$. (2.1) is used only between knots at bounded distance. The maximal function is taken on $[0,R]$, with $\|e'\|_{L^1(0,R)}\le\sqrt R\,\|e'\|_2$. The mass of $[0,R]$ is below one, which plays no role (A, Theorem 4(c)).
* **Lemma 8(a) on $[0,R]$. Correct.** Comparisons are between knots inside one cell, so the end $0$ is not special. $\sum_S\sqrt{qw}\le1$ becomes $\le\sqrt R$. This is harmless, because $A'\to\infty$ at fixed $R$.
* **The two ends together. Correct.** Bins are assigned by their first observation, so $m=m_{[0,R)}+m_{[R,\infty)}$ exactly. A bin across $R$ is counted once. No step uses both ends in one comparison, apart from Lemma 1 through the global norm.
* **Proposition 6 of OR, one-sided. Correct, but the reason in the note is not enough (I1).** See below.
* **Beyond $B=\sqrt{nb}$. Correct.** $P(X>B)=o(1/B)$ from the monotone tail and $\int\sqrt f<\infty$, as on the line. $\int^\infty f^{2/3}x^{-1/3}<\infty$ and $I(f)<\infty$ follow one-sidedly too.
* **Contents. Correct.** A, section 7, on $V_h\subset(0,R)$. The discarded share is $\omega_G+C_*I_{[0,R]\setminus G}(f)$ plus the tail share, and all of it tends to zero in the usual order.
* **Almost surely. Correct.** Countably many $R$, $G$, $A$, $h$, $a$, and failure probabilities $O(n^{-D})$ or $\exp(-cn^{1/3})$.

### I1 (gap). The mirrored points in the tail

"On $x\ge R$ the mirrored points contribute at most $Ce^{-cR^2/b^2}$ to $g$. So ..." treats them as a negligible perturbation of the ordinary estimate. In A (5.1) and PT (1) a perturbation of $g$ costs $n\sqrt{|S|}\,\|\cdot\|_{2,S}$ bins, so it would have to be $o(n^{-1/3})$. That is true for $b=o((\log n)^{-1/2})$, but section 11 allows **every** $b\to0$. For $b=1/\log\log n$ and $f(0)>0$ the mean of the mirrored part near $x=R$ is of order $e^{-(1+o(1))R^2/(2b^2)}=n^{-o(1)}\gg n^{-1/3}$.
A second point: $f$ extended by $0$ is not in $H^1(\mathbb R)$ if $f(0)>0$. So Proposition 6 cannot be quoted for the ordinary estimate either.

*Repair.* Do not split off the mirrored part. Run the proof of Proposition 6 with $\mathbb Eg=\varphi_b*\tilde f$ and the reflected kernel. The term $(1+\|f'\|_1)\,r\,e^{-r^2/(16b^2)}$ is already in $Q$, and it covers the mirrored points as mean, as noise and as variance. For $S=[r,2r)$, $r\ge R\ge1$, $f$ monotone from $R/4$ on:

1. *Mean.* $\mathrm{TV}_S(\varphi_b*\tilde f)\le\mathrm{TV}_{[r/2,5r/2]}(f)+2\|f'\|_1\Pr(b|Z|>\frac r2)\le f(\tfrac r2)+4\|f'\|_1e^{-r^2/(8b^2)}\le CQ/r$.
2. *Mean square of the noise.* $k_b(y,x)^2\le2\varphi_b(y-x)^2+2\varphi_b(y+x)^2$ and $\varphi_b^2=\frac1{2\sqrt\pi\,b}\varphi_{b/\sqrt2}$. So $\mathbb E\|\xi\|_{2,S}^2\le\frac C{nb}\{\Pr(X+\tfrac{bZ}{\sqrt2}\in S)+\Pr(\tfrac{bZ}{\sqrt2}\ge r)\}\le\frac{CQ}{nb}$, since the second probability is at most $e^{-r^2/b^2}$.
3. *Variance in Bousquet's inequality.* For $h\in L^2(S)$, $\|h\|_2\le1$, the function is $(\varphi_b*h)(X)+(\varphi_b*h)(-X)$. The new part has second moment at most $\|f\|_\infty\int_0^\infty\!\int_r^\infty\varphi_b(y+x)^2dy\,dx\le C\|f'\|_1e^{-r^2/b^2}\le CQ/r$. So $\sigma^2\le CQ/r$. The envelope is at most $Cb^{-1/2}$.

So (3.1) and (3.2) of OR hold as they stand, and the sum over shells is unchanged: $\sum_rre^{-r^2/(16b^2)}$ and its roots tend to zero as $b\to0$.
I checked the three bounds by hand, and numerically for $f=e^{-x}$, $b\in\{0.2,0.3\}$, $r\in\{1,2,4\}$: with $C_0=1$ and the factor $1+\|f'\|_1=2$ the ratios to $Q/r$, $Q$, $Q/r$ are at most $0.40$, $0.11$, $0.33$.

For bounded $nb^3$ the issue does not arise: there $b\le Cn^{-1/3}$ and the mirrored part is $O(n^{-D})$. Theorem 14 is not affected.

## 2. The main theorem, case by case

"P" is in probability, "as" is almost surely. The tolerance is $o(n^{-7/3})$, and $o(\min\{n^{-7/3},(nb)^{-7/2}\})$ for the uniform density. The proofs give the claims uniformly over the fits in each case.

**Part 1, $\int_I\sqrt f<\infty$.**

| $I$ | $nb^3$ | Mode | Place | Holds |
|---|---|---|---|---|
| $[0,1]$, $f$ not uniform | bounded | as | LL (7.4), "General sequences", contents section 8 | yes |
| | $\to\infty$ | as | A, Theorem 2(a) with Theorem 1(b), (c). Same form by domination, $\Phi(s)\le C(1+s^{1/6})$ | yes |
| | neither | P | LL section 7, subsequences | yes |
| $[0,1]$, uniform | any, $n^{-1+\delta}\le b\le n^{-\delta}$ | as | LL (7.4) with $K_nf'^2=0$, section 8 | yes |
| $\mathbb R$ | $\to K\in(0,\infty)$ | as | LL Theorem 2(b) | yes |
| | $\to0$ | as | LL Theorem 2(c) | yes |
| | bounded, no limit | as | LL Corollary 13, last step | yes |
| | $\to\infty$ | as | OR, Theorem 3, first part | yes |
| | neither | P | LL Corollary 13 | yes |
| $[0,\infty)$ | $\to K\in[0,\infty)$ | as | LL Theorem 14, case G, reflection (Theorem 2(b), (c) on $I$) | yes |
| | bounded, no limit | as | **not stated anywhere** | I2 |
| | $\to\infty$ | as | LL section 11 | yes, with I1 |
| | neither | P | LL section 11, last sentence, with Theorem 14 for $K<\infty$ | yes |

A uniform density exists on $[0,1]$ only.

**Part 2, $\int_I\sqrt f=\infty$, $nb^3$ bounded, almost surely.** $[0,1]$: empty, as $\int_0^1\sqrt f\le1$. $\mathbb R$: LL, the paragraph after Corollary 13, with Theorem 2(a), (c). $[0,\infty)$: Theorem 14 if $nb^3$ converges. **Without a limit: I2.**

**What is rightly not claimed:** $\int_I\sqrt f=\infty$ with $nb^3\to\infty$ or neither.

*The last line* ($m\sim\kappa n^{2/3}\int(f|f'|)^{1/3}$). Correct: $\sqrt{n/b}=n^{2/3}(nb^3)^{-1/6}$, and $(nb^3)^{-1/6}\sqrt f\,\Phi(nb^3f'^2/f)\le C\{\sqrt f+(f|f'|)^{1/3}\}$ for $nb^3\ge1$.

*One $\Phi$ for all three intervals.* Correct: Theorem 14 gives a $\Phi_k$ that depends on the kernel only, and for the Gaussian it is that of Theorem 1.

### I2 (gap). Bounded $nb^3$ without a limit on $[0,\infty)$

Theorem 14 transfers Theorem 2, and Theorem 2 assumes $nb^3\to K$ or $b=o(n^{-1/3})$. The path argument for bounded sequences is written on $[0,1]$ (section 7) and on $\mathbb R$ (Corollary 13 and the paragraph after it). The last sentence of section 11 covers only sequences that are *neither* bounded nor tend to infinity. Subsequences alone give convergence in probability, not almost surely. The argument of Corollary 13 carries over word for word, because the events behind Theorem 14 (section 7, Lemma 5 with (B2) and (B3), the tail bounds (3.2) of OR) concern $b_n$ and not $K$. The text below says this.

### Replacement for all of section 11 (repairs I1, I2, I4)

> ## 11. The half-line
>
> Let $f\in H^1[0,\infty)$ be a density, $\tau_n=o(n^{-7/3})$, and $\tilde f$ the even extension of $f$. $\tilde f'\in L^2(\mathbb R)$, and $\mathbb Eg=\varphi_b*\tilde f$ on $[0,\infty)$.
>
> **$nb^3\to\infty$.** Let the tail be eventually monotone, $\int\sqrt f<\infty$ and $b\to0$. Then $\int|f'|<\infty$. The proof of OR, Theorem 3, applies:
>
> * *Conditions (P) and (D) of A on $[0,R]$, up to the end $0$.* $(\mathbb Eg)'=\varphi_b*\tilde f'\to f'$ in $L^2(0,\infty)$. The noise of $g'$ is that of a kernel estimate from the sample and its mirror image, as on $[0,1]$ in A, Theorem 2. Both conditions hold almost surely for all integers $R$.
> * *Lemma 1 of A* needs $\|g-f\|_{L^2(0,\infty)}\to0$ almost surely. This is shown as in A, Theorem 4(a): the bias is at most $\|\varphi_b*\tilde f-\tilde f\|_2\to0$, the noise has mean norm at most $C(nb)^{-1/2}$, and one observation changes it by at most $C/(n\sqrt b)$.
> * *The rest of $[0,R]$* is A, Lemma 8(a). It compares between knots inside one cell, so the end $0$ is not special.
> * *The tail.* The proof of OR, Proposition 6, works on each side separately. Use it on $S=[r,2r)$, $r\ge R\ge1$, with $\varphi_b*\tilde f$ for $\varphi_b*f$ and the reflected kernel. The mirrored points are covered by the term $(1+\|f'\|_1)\,r\,e^{-r^2/(16b^2)}$ in $Q$: they add at most $4\|f'\|_1e^{-r^2/(8b^2)}$ to $\mathrm{TV}_S(\mathbb Eg)$, at most $\frac C{nb}e^{-r^2/b^2}$ to $\mathbb E\|\xi\|_{2,S}^2$, and at most $C\|f'\|_1e^{-r^2/b^2}$ to the variance in Bousquet's inequality. So (3.1) and (3.2) there hold. (They cannot simply be dropped: if $b$ tends to zero slowly, their part of $g$ is larger than $n^{-1/3}$.) Beyond $\sqrt{nb}$ there are $o(n^{2/3})$ observations, as there. So $\lim_{R\to\infty}\limsup_nn^{-2/3}m_{\{x>R\}}=0$ almost surely.
>
> Hence $m/n^{2/3}\to\kappa\int_0^\infty(f|f'|)^{1/3}$ almost surely, uniformly over the fits, with Borel contents.
>
> **$nb^3$ bounded, $b\ge n^{-1+\delta}$.** If $nb^3$ converges this is Theorem 14. In general fix a path on which the almost sure statements behind Theorem 14 hold: those of section 7, Lemma 5 with (B2) and (B3), and the tail bounds of section 9(b), (c). They concern $b_n$ and not $K$. So, as in Corollary 13 and the paragraph after it, the law holds almost surely if $\int\sqrt f<\infty$ and the tail is eventually monotone, and $m\sqrt{b/n}\to\infty$ almost surely, for every $f\in H^1[0,\infty)$, if $\int\sqrt f=\infty$.
>
> **Other sequences.** If $nb^3$ is neither bounded nor tends to infinity, pass to subsequences as in Corollary 13. This gives the law in probability. $\blacksquare$

The line under the main theorem should then read:

> It collects Theorem 1, Theorem 2 with Corollary 13, and for $[0,\infty)$ Theorem 14 and section 11.

### I5 (minor). Partitions of $I$

A works with partitions of $[0,1]$. The note never says so, and with three intervals it should. Replace in the introduction "A *fit* is a histogram with empirical bin masses, arbitrary real knots, and $\int(H-g_b)^2$ within $\tau_n$ of its infimum." by

> A *fit* is a histogram on a partition of the interval in question ($[0,1]$, $[0,\infty)$, $\mathbb R$), with empirical bin masses, arbitrary real knots, and $\int(H-g_b)^2$ over that interval within $\tau_n$ of its infimum.

### I7 (minor). "The oracle's count" on $[0,\infty)$

That $\kappa n^{2/3}I(f)$ is the *oracle's* count on $[0,\infty)$ is the "Remark (half-line)" in theorems.md, marked "Written, not refereed". Under the hypotheses here it is right. With $w_j=2^jr\,f(2^jr)$, monotonicity gives $\sum_jw_j^{2/3}\le C\int f^{2/3}x^{-1/3}+C<\infty$, so (T) holds and Theorem A of theorems.md applies, up to a bounded number of bins at $0$. The formula for $m$ does not depend on this. No change of text is needed.

## 3. Theorem F against the main theorem

Same: intervals, hypotheses, tolerance, formula, $\Phi$, uniformity, part 2 with "almost surely".

**Less (I6, minor).** F leaves out when the convergence is almost sure, and in which sense the contents are Borel.
**More (I3, gap).** "Other boundary corrections do not change the law. Other kernels change only $\Phi$, for bounded $nb^3$." The condition is attached to the kernels only. For corrections other than reflection LL has a proof only for bounded $nb^3$ or uniform $f$ (Theorem 14, Remark 3 of section 10), and only under (B1) to (B3). Report G, m2, removed the same overclaim from limit-law.md. The kernels are also restricted there.

*Replacement texts for theorems.md.* The sentence that defines $m$:

> Let $m$ be the number of occupied bins of any fit on a partition of $I$ whose loss $\int_I(H-g_b)^2$ is within $o(n^{-7/3})$ of the infimum, all real knots allowed.

After the display in the first bullet:

> in probability, uniformly over the fits, and the contents converge to Borel(1) in total variation. Both hold almost surely if $nb^3$ is bounded, if $nb^3\to\infty$, or if $f$ is uniform. $\Phi:[0,\infty)\to(0,\infty)$ is continuous and independent of $I$, $f$ and $b$, with $\Phi(s)\sim\kappa s^{1/6}$ as $s\to\infty$.

The first two sentences of the paragraph after the bullets:

> For bounded $nb^3$, and for the uniform density, two things are known beyond this. The usual boundary corrections (pointwise renormalization, boundary kernels, the linear form of the local linear estimate) do not change the law. Another symmetric kernel with compact support and Lipschitz derivative changes only $\Phi$.

The sentence on beta and gamma kernels is marked as not refereed and may stay.

In the status line, once the repairs are in, replace "The half-line with $nb^3\to\infty$ (section 11) is written and not refereed." by

> The half-line (section 11) and the collected statement were read in report I. Its repairs are made and were not reread.

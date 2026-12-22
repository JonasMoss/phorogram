# Referee report B on attainment.md: Theorems 2, 3, 4, grids, section 10

Scope: Theorems 2 to 4 with section 8, the grid sketch, section 10. Theorem 1 is taken as given. I have not seen the other report.

## 1. Verdicts

| Claim | Verdict |
|---|---|
| Theorem 2(a), every $f\in H^1[0,1]$, every deterministic $b\to0$, $nb^3\to\infty$, almost surely | **Correct**, also when $nb^3$ grows slower than $\log n$. (P) and (D) are verified as stated |
| Theorem 2(b), uniform over $[b_1,b_2]$ | **Correct**. It even holds almost surely (issue 4) |
| Theorem 2(c), all three parts at once | **Correct**. The citation for the risk is the wrong one (issue 7) |
| Theorem 3, lower bound $c_fb^3$, risk fails for $b\gg n^{-2/9}$ | **Correct**. The proof gives more: failure already at $b\asymp n^{-2/9}$ (issue 3) |
| Theorem 3, converse for $H^2$ | **Correct** |
| Remark after Theorem 3, "the first bin of $H_g$ has length of order $b$" | **False as stated** (issue 2). Theorem 3 does not use it |
| Theorem 4(a) | **Correct**, given Theorem 1. One sentence missing (issue 8) |
| Theorem 4(b), exponent $1-\frac{2\alpha}{3(1+\alpha)}$, $\alpha<1$ | **Correct**. The comparison with the oracle is fair once both tails are controlled (issue 6) |
| Theorem 4(c), count and contents | **False for some $f\in H^1(\mathbb R)$**, for fixed $M$ and for $M_n\to\infty$ (issue 1). Easily repaired |
| Theorem 4(c), risk | **Correct** |
| "Slowly enough, depending on $f$" | **Needed** in this generality (section 3) |
| Grid sketch | **Correct as a sketch** |
| Explanation of the 20% excess for the normal | **Right mechanism**, now tested directly. The rate $n^{-4/15}$ is not supported by the data (issue 9) |
| Open point 2, "expected true if $nP\{f\le1/(nb)\}=o(n^{2/3})$" | **Wrong criterion**, by heuristic and simulation. It misjudges the Cauchy with $b=n^{-1/3}\log(en)$ (issue 5) |

Nothing on $[0,1]$ is in danger. The only error in a theorem is the number of outer cells in 4(c).

## 2. Issues

**1. Theorem 4(c), number of occupied outer cells. Severity: fatal for the count and contents as stated, simple repair.**
*Location:* proof of 4(c), "Outside there are at most $2n^{1/2}+C\sqrt n$ cells".

The shells $\pm[2^jD,2^{j+1}D)$ run over all $j\ge0$, and each has at least one cell. From $j\approx n^{1/4}$ on there is exactly one cell per shell. The number of *occupied* ones is about $\sum_j\min(1,nP(S_j))$, which no power of $n$ below $n$ bounds for all $f$.

*Counterexample.* $f$ smooth, symmetric, $f=c/(x\log^px)$ far out, $1<p<\frac32$. Then $f\in H^1(\mathbb R)$, $P(S_j)\asymp j^{-p}$ for large $j$, and about $n^{1/p}\gg n^{2/3}$ outer cells are occupied. So for fixed $M$ the limit $\kappa I_{[-M,M]}(f)$ is wrong.
For growing $M_n$ take the densities of Proposition 4 in general-densities.md with $1<a<\frac32$, continued evenly and smoothly to $x<0$. They are smooth, in $H^1$, with monotone tails and $I(f)<\infty$, and $P(S_j)\asymp j^{-a}$. Again $n^{1/a}\gg n^{2/3}$ cells are occupied, while the claimed limit is finite.

Expected number of occupied one-cell shells divided by $n^{2/3}$ (one tail, $P(X>x)=(1+\log x)^{-(p-1)}$, exact formula):

| $p$ | $n=10^4$ | $10^5$ | $10^6$ |
|---|---:|---:|---:|
| 1.2 | 7.2 | 10.5 | 15.5 |
| 1.35 | 3.5 | 4.1 | 4.9 |
| 2 | 0.43 | 0.30 | 0.21 |

*Repair,* either of:

* Assume $\mathbb E|X|^\delta<\infty$ for some $\delta>0$, as Theorem 1 of theorems.md does. Then almost surely $\max|X_i|\le n^{C}$, so $O(\log n)$ shells are occupied and the count is $O(\sqrt n)$. Nothing else changes.
* Without a moment: use the shells for $j<J=\lceil\log_2n\rceil$ and then, on each side, **one** cell from $2^JD\ge n$ to beyond $\max|X_i|$, at least $2^JD$ long. Further out all cells are empty.
  Outer cells: $O(\sqrt n)$ for every sample. The extra loss is at most $2\int H^2+2\int f^2\le\frac{C}{n}+2\int_{|x|\ge n}f^2=O(1/n)$ for monotone tails, since then $f(x)\le C/|x|$.

A partition that does not look at the data cannot work for all $f$. If the $n$th one is fixed in advance, spread mass $2^{-k}$ evenly over $2^{-k}n_k$ of its cells, along a sparse sequence $n_k$. (Sketch.)
theorems.md, last bullet of "Attainment", inherits the error and needs the same condition.

**2. "The first bin of $H_g$ has length of order $b$." Severity: minor, but false.**
*Location:* remark after the proof of Theorem 3. Also "the first bin" in the question put to the referees.

What the proof gives. $\|\Phi_c\|^2=o_P(b^3)$ forces one bin to fill $[0,p)$ up to $o_P(b)$, unless $p=o_P(b)$. So with probability tending to one *some bin of length at least $\frac\eta3b$ starts within $o_P(b)$ of $0$*.

The first bin itself is short: for every $\varepsilon>0$, $\Pr\{\text{first bin}\ge\varepsilon b\}\to0$ if $f(0)>0$.
*Proof.* Let $f'(0)>0$ and let the first bin be $[0,r)$, $r\ge\varepsilon b$. By Lemma 1, $r\to0$. For $x\asymp1/n$, $\Delta_g\ge c\min(r^2/b,r)-O_P(r(nb^3)^{-1/2})>0$, of order at least $\varepsilon^2b$. If $z=A(x)-P_n[0,x)$ goes from negative to positive at $x_0>0$, then just after $x_0$ the gain $2z\Delta_g-z^2w/(ab')$ is positive.
Up to $z\approx\Delta_gab'/w$ it reaches order $b^2/n\gg n^{-7/3}$, unless the next observation comes first, and that has probability tending to zero. On the scale $1/n$, $P_n$ is a Poisson process and $z$ its recurrent centered walk, because the slope of $A$ is $f(0)(1+o_P(1))$. So such an $x_0\le K/n$ exists with probability tending to one as $n\to\infty$, then $K\to\infty$. If $f'(0)<0$ use the points just before $x_0$. $\square$

*Simulation,* $f=\frac12+x$, knots moving continuously (own solver):

| $n$, $b$ (samples) | first bin $/b$ | share with first bin $>0.1b$ | longest bin starting in $[0,b)$, $/b$ |
|---|---:|---:|---:|
| $10^3$, $0.5n^{-1/5}$ (60) | 0.17 | 0.37 (0.06) | 0.70 |
| $10^4$, $0.5n^{-1/5}$ (24) | 0.09 | 0.25 (0.09) | 0.68 |
| $3\cdot10^4$, $0.5n^{-1/5}$ (6) | 0.009 | 0/6 | 0.65 |
| $10^4$, $2n^{-1/5}$ (12) | 0.11 | 1/12 | 1.01 |

*Repair:* write "a bin of length of order $b$ starts within $o_P(b)$ of the end point". Section 10 already reports the longest bin, which is the right quantity.

**3. Theorem 3 is stated too weakly. Not an error.** The proof uses only $nb^3\to\infty$. It gives $\int_0^{\eta b}(H-f)^2\ge c_fb^3$ with probability tending to one for **every** $b\to0$ with $nb^3\to\infty$. On $[\delta,1]$ the local lower bound of the oracle theorem holds for any partition. Add the two and let $\delta\to0$:
$$
\liminf_nn^{2/3}\,\mathbb E L_f(H_g)\ \ge\ C\!\int_0^1(f|f'|)^{2/3}+c_f\liminf_nn^{2/3}b^3 .
$$
So for $f\in H^2[0,1]$ with $f'(0)\ne0$ or $f'(1)\ne0$ and $nb^3\to\infty$: **the sharp risk holds if and only if $n^{2/9}b\to0$.** I recommend this form.

**4. Theorem 2(b) holds almost surely. Not an error.** Use the argument of (a) for the suprema over $b\in[b_1,b_2]$.

* *(D).* For $b\ge b_1$, $|\partial_yk_b|\le C\min(b_1^{-2},d^{-2})$ at distance $d$ from the observation. So one observation changes $\int\min(1,\sup_b\sup_{|y-x|\le n^{-1/3}}|\nu_b|)$ by at most $C/(nb_1)$, and McDiarmid gives $\exp(-ct^2nb_1^2)$.
* *(P).* $\sup_b\|\nu_b\|_2$ is a supremum over $(h,b)$ with variances at most $C\|f\|_\infty b_1^{-2}$, envelope $Cb_1^{-3/2}$ and mean at most $C(nb_1^3)^{-1/2}$. Bousquet as in the text.

Then every selector with values in $[b_1,b_2]$ is covered along the sample path. The null set depends on the sequences $b_1,b_2$. In (a) say likewise "for each deterministic sequence".

**5. Open point 2: the criterion misses the region where $nfb\gg1$ but $b\ll\ell$. Severity: gap in a stated expectation (nothing proved is affected).**
For $\ell\gtrsim b$ and $nfb\ge1$ the slope of $g$ is mostly noise, of size $(f/(nb^3))^{1/2}$. Bins then have length of order $b$ in clusters, and scaling gives $c\,(nf/b)^{1/2}$ bins per unit length.
On $f=1$ I find $m/\sqrt{n/b}=0.93,1.10,0.70,0.74,1.02,0.94$ for $(n,b)=(10^3,.15),(10^3,.3),(4\cdot10^3,.08),(4\cdot10^3,.15),(4\cdot10^3,.3),(10^4,.1)$, with errors about 0.05. The predicted excess is
$$
c\sqrt{\frac nb}\int_{\{\ell>b,\ nfb>1\}}\!\sqrt f\,dx+nP\{nfb\le1\},\qquad \sqrt{n/b}=n^{2/3}(nb^3)^{-1/6}. \tag{*}
$$

| Tail | $b=n^{-1/3}\log(en)$ | Consequence |
|---|---|---|
| $\alpha<1$ | upper end dominates, exponent of 4(b) | fails, as proved |
| $\alpha=1$ | $n^{2/3}(\log n)^{-1/2}\cdot\log n$ | excess $\asymp n^{2/3}\sqrt{\log n}$: **(ii) should fail for the Cauchy** |
| $\alpha>1$, normal | $o(n^{2/3})$ | (ii) should hold |

For the Cauchy $nP\{f\le1/(nb)\}\asymp n^{2/3}(\log n)^{-1/2}=o(n^{2/3})$, so the note's criterion says "true". By (*) one needs $(nb^3)^{1/6}\gg\log n$, for example $b=n^{-1/3}(\log en)^{a}$ with $a>2$. For $b=cn^{-1/5}$ the threshold $\alpha=\frac57$ stands.

*Simulation,* Cauchy folded to $[0,\infty)$, pilot reflected at the mode, $b=n^{-1/3}\log(en)$:

| $n$ (samples) | all bins, oracle / pilot | ratio | $x>4$, oracle / pilot | ratio |
|---|---:|---:|---:|---:|
| $10^3$ (60) | 128 / 104 | 0.82 (0.02) | 42 / 61 | 1.5 |
| $3\cdot10^3$ (24) | 265 / 247 | 0.95 (0.03) | 85 / 148 | 1.7 |
| $10^4$ (8) | 527 / 599 | 1.15 (0.06) | 178 / 364 | 2.0 |
| $3\cdot10^4$ (3) | 1090 / 1422 | 1.32 (0.13) | 378 / 833 | 2.2 |

The total ratio starts below one because $b$ is wide near the mode. The tail ratio grows, as (*) predicts. This is **not a proof**.
*Repair:* replace the criterion in open point 2 by (*), and do not list $\alpha=1$ with $\alpha>1$.

*What 4(b) itself says:* nothing about the Cauchy or the normal. At $\alpha=1$ its exponent is exactly $\frac23$ and the logarithms go the wrong way. The step $l<x_n$ also needs $\alpha<1$. For the normal the region $nfb\lesssim1$ holds only about $1/b$ observations up to logarithms.

**6. Theorem 4(b), hypotheses. Minor.** The tail bound is for $x\to\infty$ only, but the oracle count needs both tails. *Repair:* assume it for $|x|$ large, or that the left tail is monotone with some moment.
The comparison is otherwise fair: both rules use all partitions of the line, the same sample and exact near-minimization, and differ only in $g$ against $f$. The tolerance needed, $o(1/(n^2\varrho))$, is weaker than $\tau_n=o(n^{-7/3})$, so all of $\mathcal H_n$ is covered. The constant $C$ in $(\log n)^C$ depends on $\alpha$.

**7. Theorem 2(c), citation. Minor.** Theorem "feasible" of histograms.tex is for $f\in H^1(\mathbb R)$. A density on $[0,1]$ with nonzero end values is not one. *Repair:* cite note-pilot.md and main-referee.md, Part 2, where the reflected case is checked. With all partitions instead of a grid the same inequality holds, plus $\sqrt{\tau_n}$.

**8. Theorem 4(a), missing line. Minor.** "$\|e\|_{L^2(\mathbb R)}\to0$" is needed almost surely. One observation changes $\|g-\mathbb Eg\|_2$ by at most $C/(n\sqrt b)$, and the mean is at most $C(nb)^{-1/2}$. McDiarmid gives $\exp(-ct^2nb)$, summable.

**9. The 20% excess. Minor: the rate is not supported, the cause is.**

* *The cause.* I fitted the same samples to a pilot computed from an **independent** sample, same $n$ and $b=1.06n^{-1/5}$ (normal folded at 0, so $n$ here corresponds to $2n$ on the line, ratio to the oracle):

  | $n$ (samples) | same sample | independent sample |
  |---|---:|---:|
  | $10^3$ (150) | 1.16 (0.02) | 0.95 (0.02) |
  | $3\cdot10^3$ (30) | 1.19 (0.04) | 1.02 (0.04) |

  So the excess comes from the pilot following the sample it is compared with, not from the size of the slope error. This is what the note says in words, and it is a clean test to quote.
* *The place.* The shares with $|x|<0.5$ are right: about half of the extra bins at $n=3000$ and $10^4$.
* *The rate.* $(nb^3)^{-2/3}\asymp n^{-4/15}$ predicts that the excess falls by a factor 0.54 from $10^3$ to $10^4$. The table has $0.21\,(0.02)$ and $0.18\,(0.03)$, count-law.md 0.20, 0.22, 0.18, and I get $0.14\,(0.05)$ at $10^4$ and $0.19\,(0.06)$ at $3\cdot10^4$. No decay is visible.
  *Repair:* call it an asymptotic heuristic that the simulated sizes do not confirm.
* For $\frac12+x$ the scaling in $bn^{1/3}$ alone is convincing.

**10. Bousquet's inequality in (P). Minor.** The variance proxy is $\sigma^2+2U\,\mathbb EZ$, not $\sigma^2$. Here $U\,\mathbb EZ\le Cb^{-3/2}(nb^3)^{-1/2}\le Cb^{-2}$, so the bound stands. Say so.

**11. Step pilots. Minor.** The pilot *implemented* in note-pilot.md is a step density. Theorems 1 and 2 need $g$ absolutely continuous. On its own grid only cell masses matter, so there the two agree, but that grid has order $\sqrt n$ cells and does not give the count anyway. One sentence would avoid confusion.

## 3. Is "slowly enough, depending on $f$" needed?

Yes, for the class in 4(c), even after the repair. **Claim:** for every fixed sequence $M_n\to\infty$ there is $f\in H^1(\mathbb R)$ with monotone tails and $I(f)<\infty$ such that $m^-/n^{2/3}$ is unbounded in probability.

*Proof.* Let $f_0$ have tails $c/(x\log^px)$, $1<p<\frac32$, so $I(f_0)=\infty$. Build $f$ from the inside out. Suppose it is fixed up to $2^{J_k}$, and let $f^{(k)}$ be this part followed by $f_0$.
Then $I(f^{(k)})=\infty$, and the local lower bound (4(a), applied on $[-R,R]$ for each $R$) gives $n_k$ with $m^-\ge k\,n_k^{2/3}$ with probability at least $1-\frac1k$ under $f^{(k)}$.
Beyond $2^{J_k}$ replace $f_0$ by a smooth staircase. In shell $j$ it has total steep length $2^{-j/2}$, spread over many steps. This costs $I\le C2^{-j}$ and $\int|f'|^2\le C2^{-3j/2}$, whatever the number of steps. With enough steps, $\|f-f^{(k)}\|_1\le1/(kn_k)$ for all $k$.
The rule uses only the data, so the law of $m^-$ at $n_k$ changes by at most $1/k$ in total variation. $\square$

The same argument shows more: **no rule that uses only the data has $m/n^{2/3}\to\kappa I(f)$ in probability for all $f\in H^1(\mathbb R)$ with monotone tails,** because $I$ is not continuous in the right sense. With a moment and $s>1$ I expect $M_n=(nb^3)^{1/3-\epsilon}$ to do, since by (*) and Cauchy–Schwarz the excess on $[-M_n,M_n]$ is at most $Cn^{2/3}(nb^3)^{-1/6}M_n^{1/2}$. Heuristic.

## 4. Theorem 3 against the other notes

**No conflict.**

| Source | Setting | Bandwidth | Relation to Theorem 3 |
|---|---|---|---|
| note/histograms.tex | $\mathbb R$, plain estimate | $n^{-1/3}\log(en)$, $s>1$ | no end points, no reflection |
| whole-line-pilot.md | $\mathbb R$, plain estimate | $cn^{-1/5}$ for $s>\frac53$ | none: $(\mathbb Eg)'=\varphi_b*f'$, bias $O(b^{\min(s,2)})$. A corner of $f$ inside the line has $s<\frac32$ and is excluded |
| whole-line-pilot.md, "Why change domains?" | $[0,1]$, reflected | | already has the boundary bias $b^3$, $n^{-3/5}$ for $b\asymp n^{-1/5}$. Agrees |
| note-pilot.md | $[0,1]$, reflected | $0.34\,\mathrm{sd}\log(en)n^{-1/3}=o(n^{-2/9})$ | covered by 2(c) and the converse. It says $n^{-1/5}$ "does not justify" the result. Theorem 3 shows that it fails |

Two cautions for the paper. The threshold $s>\frac53$ must not be carried over to $[0,1]$. And note-pilot.md points out that its bandwidth is close to $\mathrm{sd}\,n^{-1/5}$ at practical $n$: the *sequence* matters, not the value.

**Numerical check.** Exact dynamic program over all partitions on a grid of 80 to 130 times $n^{1/3}$ cells, $f=\frac12+x$. The noise-free limit ($f=y$, $g=\mathbb E|y+Z|$, unit $b$) has a long bin on $[0,1.04]$ and strip loss $0.094\,f'(0)^2b^3$ per end. So I predict $n^{2/3}\mathbb EL_f(H_g)\approx0.22+0.1875\,n^{2/3}b^3$ when $nb^3$ is large:

| $n$ | $b$ | grid oracle | $H_g$ | predicted |
|---|---|---:|---:|---:|
| $10^4$ | $2n^{-1/5}$ | 0.18 | 3.13 (0.49) | 2.99 |
| $10^5$ | $2n^{-1/5}$ | 0.20 | 3.34 (0.30) | 3.45 |
| $10^5$ | $0.5n^{-1/5}$ | 0.20 | 0.26 (0.01) | 0.27 |
| $10^6$ | $0.5n^{-1/5}$ | 0.22 | 0.28 (0.02) | 0.28 |

(10, 10, 20, 6 samples.) Order and constant fit. With a small factor in front of $n^{-1/5}$ the failure is real but invisible: the extra term grows like $n^{1/15}$.

## 5. What I rederived

* **Theorem 2, bias.** $r_n\le C\mathcal M(\tilde f'-\psi)+|\tilde f'-\psi|+o(1)$ on the circle of length 2. Only $\int r_n\to0$ is needed. $r_n$ is deterministic and serves all $b\le b_2$.
* **Theorem 2, noise in mean.** $\mathbb E\nu_b^2\le C\|f\|_\infty/(nb^3)$, also for the scaled derivatives. The mixed derivative makes the Sobolev inequality on rectangles valid. The dyadic sum is geometric. $n^{-1/3}\le b_1$ for large $n$, so the window in (D) is covered.
* **Theorem 2, almost surely without a rate.** The point is that the mean tends to zero and only a *fixed* deviation $t$ must be excluded.
  * (D): bounded differences $C/(nb)$, exponent $ct^2nb^2\ge ct^2n^{1/3}$.
  * (P): bounded differences would give only $\exp(-ct^2nb^3)$, which is not summable when $nb^3\ll\log n$. Bousquet uses the weak variance $C\|f\|_\infty b^{-2}$ in place of $b^{-3}$ and gives $c\min(nb^2t^2,nb^{3/2}t)\ge c_tn^{1/3}$. So the choice of inequality is essential and correct.
* **Conditions (P), (D) literally.** $g$ is smooth, $|g'-f'|\le r_n+|\nu_b|$ everywhere $f'$ exists, $\int\min(1,\sup\nu)\to0$. For uniform $f$ they hold too, but Theorem 1 excludes it.
* **Theorem 2(c).** $b^{2+2\alpha}$ and $1/(nb)=n^{-2/3}/\log(en)$ are $o(n^{-2/3})$, and $nb^3=\log^3(en)$.
* **Theorem 3.** The change of $L_g$ under merging, both partial integrations, $\Psi\ge0$, $2\langle\Phi_c,g\rangle\le(\frac14+o(1))\|\Phi_c\|^2+o_P(b^3)$, the primitive of $\xi_c$, $b\sqrt{b/n}=o(b^3)$ exactly when $nb^3\to\infty$, and the last sum: $p^3+(\eta b-p)^3\ge(\eta b)^3/4$. Uniform in $H$. Merging only removes knots, so the theorem holds on every grid. The converse: $\|\cdot\|_2^2=O(b^3+1/(nb))$.
* **Theorem 4(a).** All pilot facts are used on $[-R,R]$ only, except $\|e\|_2$ (issue 8). $I(f)=\infty$ by exhausting with $G_j$.
* **Theorem 4(b).** The loss on a new bin, the gain $\ge\frac1{4n^2\varrho}$ per isolated observation, $n^{-4}$ errors, at most $C/(n^2\varrho)$ for each remaining part, and the case $l<x_n$: $-\frac43-\frac2{3(1+\alpha)}<-\frac53$ exactly for $\alpha<1$. Also the exponent: $x_n^{-\alpha}n$ with $x_n\approx n^{2/(3(1+\alpha))}$.
  Numerically, $f=\frac\alpha2(1+|x|)^{-1-\alpha}$, $\alpha=\frac12$, folded, $b=n^{-1/3}\log(en)$: oracle 162, 335, 709 and pilot 262, 630, 1680 bins at $n=10^3,3\cdot10^3,10^4$ (18, 10, 3 samples). Ratios 1.63, 1.89, 2.38. Fitted exponents 0.64 and 0.81, theory $\frac23$ and $0.778$.
* **Theorem 4(c).** Shell bias $\le4P(S_{j-1})^2/(N_j\ell_j)$, noise $N_jP(S_j)/(n\ell_j)$, $D\sqrt n=n^{2/3}$. Knots at $\pm M_n$ and cells of width $n^{-1/3}$ beyond a fixed $A$ do not change the oracle constant. The diagonal choice of $M_n$ is fine.
* **Grids.** Whole bins with large $\int_B|e'|$: the long ones meet $o(T)$ roots, the short ones lie in $E_n$ or $B_n$. Snapping moves $z$ by $o(n^{-2})$ when $G_n\gg n^2$.
* **Section 10.** $\ell/b\asymp n^{-2/15}$ and the share $(nb^3)^{-2/3}$ near a quadratic mode.

## 6. On trust

* Theorem 1 and everything in sections 2 to 7, the constant $\kappa$, theorems.md Theorem 1, TOL Theorem 3, Proposition 4 of general-densities.md.
* The oracle risk constant and its local lower bound (main-referee.md, Part 2).
* McDiarmid, Bousquet, maximal function, extension in $H^\alpha$.
* The author's simulations were not rerun. My solver is separate code. It is exact on grids. For moving knots it refines around a coarse optimum and cuts off very long bins, so those counts are approximate. It agrees with the project's oracle count for $\frac12+x$ at $n=1000$ (74.4 (2.4) against 72.1).
* Not proved here: (*), the Cauchy claim, the constant 0.094, the universal $M_n$. The proofs in issues 1, 2, 4 and section 3 are mine and unread by others.

## 7. Clean statement for a paper

> **Theorem (attainment on $[0,1]$).** Let $f\in H^1[0,1]$ be a density, not uniform, and $X_1,X_2,\dots$ iid from $f$. Let $g_b$ be the Gaussian kernel estimate from $X_1,\dots,X_n$, reflected at $0$ and $1$. Let $0<b_1\le b_2$ be deterministic sequences with $b_2\to0$ and $nb_1^3\to\infty$.
> Among histograms on partitions of $[0,1]$ with empirical bin masses let $\hat H_b$ be any one with $\|\hat H_b-g_b\|_2^2\le\inf_H\|H-g_b\|_2^2+\tau_n$, $\tau_n=o(n^{-7/3})$. Let $m$ be its number of occupied bins and $D_k$ the number with $k$ observations.
>
> 1. *Count and contents.* Almost surely, uniformly over $b\in[b_1,b_2]$ and over all such $\hat H_b$,
> $$\frac m{n^{2/3}}\to\kappa\int_0^1(f|f'|)^{1/3},\qquad\sum_{k\ge1}\Bigl|\frac{D_k}m-\frac{e^{-k}k^{k-1}}{k!}\Bigr|\to0 .$$
> 2. *Risk.* If $f\in H^s[0,1]$, $s>1$, and $b=n^{-1/3}\log(en)$, then also $n^{2/3}\,\mathbb E\|\hat H_b-f\|_2^2\to C\int_0^1(f|f'|)^{2/3}$, the constant of the oracle that knows $f$.
> 3. *Wide bandwidths.* Let $f\in H^2[0,1]$ with $f'(0)\ne0$ or $f'(1)\ne0$, and let $b\to0$, $nb^3\to\infty$ be deterministic. Then the limit in 2 holds if and only if $n^{2/9}b\to0$. In particular $b=cn^{-1/5}$ gives the oracle count and contents but not the oracle risk.

Part 1 uses Theorem 1 of attainment.md, with issue 4 for the uniformity in $b$. If only what is written there is wanted, take $b_1=b_2$, or replace "almost surely" by "in probability". Part 3 uses issue 3. The count needs exact minimization or a grid with many more than $n^2$ cells. The risk needs only many more than $n^{1/3}$.

---

# Second reading

Read: the revised attainment.md (section 12 lists the changes) and attainment-referee-a.md. Sections 1 to 7 above are the first report and are left as they were. Where they differ from this part, this part counts.

## S1. Verdicts

| Item | Verdict |
|---|---|
| Theorem 5 (tails $x^{-2}$), new | **Correct**, given section 3 of general-densities.md. One line of the proof is false as written, (8.3), and is repaired by subtracting a constant (S2, issue 1) |
| Theorem 5 at $a=2$ | **Correct.** The count does fail there |
| Theorem 5 for the exact Cauchy, and the oracle comparison | **Correct**, covered and fair |
| Theorem 4(c) with $\mathbb E\lvert X\rvert^\delta<\infty$ | **Correct** |
| Remark 1, one data-dependent last cell | **Correct** |
| Remark 2, no universal $M_n$ without a moment | **Correct** |
| Theorem 3(a), (b), (c), if and only if | **Correct** |
| Theorem 2(b), almost surely | **Correct**, proof complete |
| "What the fit looks like near the end" | **Correct** |
| "It is in general not the first bin" | **Correct**, and more careful than my version |
| My wording "starts within $o_P(b)$" | **The author is right:** it did not follow from the proof. It is true, by an extra argument (S3) |
| Main theorem on $[0,1]$, parts 1 to 3 | **Proved in the note as stated** (S5) |
| Report A, seven issues | **Six settled, one (A5) with a wrong phrase** (S2, issue 2) |

## S2. Issues

**1. Theorem 5, (8.3): the bias of the tilt is not small near $x$. Severity: minor, false line, one-word repair.**
With $\Theta=\int\theta$ the bias of $\zeta$ is $\lambda\gamma b^2(\Theta-\varphi_1*\Theta)$. Where $\theta(s)=s$, $\Theta=\frac{s^2}2+$ const, so this is $-\frac12\lambda\gamma b^2$: **constant, not exponentially small.** It is $+\frac12\lambda\gamma b^2$ for $K<|s|<2K$. Numerically, for $K=8$: $-0.500,-0.500,-0.494,0.000,0.494$ at $s=0,3,6,8,10$.
So (8.3) fails for $|y-x|<Kb/2$ once $\lambda>2B$ or so.
*Repair:* state (8.3) for $\zeta(y)+\frac12\lambda\gamma b^2$, or for $\zeta(y)-\zeta(x)$. Nothing else changes, because (8.3) enters step 1 only through increments $\zeta(R)$. If both ends of $R$ are within $Kb/2$, the constant cancels. Otherwise $|R|\ge(\frac K2-1)b$ and the term $C\lambda^2/K$ is already there.

**2. Section 4, second proof of Lemma 5(2). Severity: minor, wrong quotation.**
"With the supremum over all sets of measure at most $\sqrt\delta$ **inside** the expectation" contradicts the source. In compact-h1-counts.md, (2), the supremum is **outside** the probability, and the note there says that the other version would be false.
*Repair:* write $\sup_{|D|\le\sqrt\delta}\mathbb E K_J(D)^8\le\varpi(\sqrt\delta)$, the supremum outside. This is enough, since each $D_J$ is one deterministic set. The first proof, by Proposition 9, is not affected.

**3. Theorem 5, truncated kernel. Minor.** For $\zeta$ to be local, normalize the truncated kernel to mass one. Otherwise observations far to the left contribute. The error stays below $n^{-8}$.

**4. Theorem 5, "$\liminf m^-/n^{2/3}>\kappa I(f)$" at $a=2$. Minor.** What is proved is $\Pr\{m^-\ge(\kappa I(f)+c'/2)n^{2/3}\}\to1$. Write this. It needs $I(f)<\infty$. This holds for the Cauchy, but not for every density allowed in Theorem 5, because the left tail is free there. So keep "for the Cauchy density" in front of "it fails for all $0<a\le2$".

**5. Theorem 4(c), growing core. Minor.** $\mathbb E|X|^\delta<\infty$ alone does not give $I(f)<\infty$ (oscillating tails). The statement is then $m^\pm/n^{2/3}\to\infty$ and still true. Say "with $\kappa I(f)=\infty$ allowed", or assume $I(f)<\infty$ as Remark 1 does.

**6. Main theorem, the sentence on grids. Minor.** That a grid with many more than $n^2$ cells *suffices* for the count is only a sketch in the note. That order $n^2$ is *needed* is proved for $g=f=\frac12+x$. The sentence is outside the theorem. Mark it.

## S3. The long bin near the end: who is right

The author is right about my sentence. $\|\Phi_c\|^2=o_P(b^3)$ allows a bin of length $\frac\eta4b$ at $0$ followed by a longer one at $p=\frac\eta4b$. The author's version is correct: if $p\ge\frac\eta3b$, one bin fills $[0,p)$ up to $o_P(b)$, otherwise the next one covers $[p,\eta b)$.

The stronger form is nevertheless **true**, with sharp constants. Let $h=2\Phi-1$ and let $q_*=1.0409$ be the positive root of $\int_0^qy(\frac12-h(y))dy=0$.

> **Claim.** Let $f$ be $C^1$ near $0$, $f'(0)\ne0$, $b\to0$, $nb^3\to\infty$, and fix $R>q_*$. With probability tending to one, for all $H\in\mathcal H_n$ at once: one bin has ends within $o_P(b)$ of $0$ and of $q_*b$, all other bins starting in $[0,Rb]$ have length $o_P(b)$, and $\int_0^{Rb}(H-f)^2\ge(\frac{q_*^3}{12}-o_P(1))f'(0)^2b^3$, $\frac{q_*^3}{12}=0.0940$.

*Proof.* Let $f'(0)=c_0>0$, lengths in units of $b$.

1. *Saving of a long bin.* Let $\Phi_f$ be the step function of bin means of $f$. For one bin $[p,q]$ in $[0,2R]$
$$
\int(f-g)^2-\int(\bar f-g)^2=c_0^2b^3\,\{\Gamma(p,q)+o_P(1)\},\qquad\Gamma(p,q)=\int_p^q(y-p)(q-y)\bigl(\tfrac12-h(y)\bigr)dy ,
$$
since $f'=c_0(1+o(1))$ and $\int|g'-c_0h|=o_P(b)$ there.
2. *Noise is negligible.* $L_g(H)\ge\|\Phi_f-g\|^2+2\langle\xi,\Phi_f-g\rangle$, and the last term is $O_P(b\sqrt{b/n})=o_P(b^3)$, uniformly in $H$. Bins of length about $n^{-1/3}$ lose $O_P(bn^{-2/3}+b^2n^{-1/3})=o_P(b^3)$ against $\int(f-g)^2$. So $\sum\Gamma$ over the bins of $H$ is within $o_P(1)$ of its supremum over families of disjoint intervals.
3. *There is a knot in $[Rb,2Rb]$* for large $R$. Otherwise cut out the middle half of this interval. The gain is at least $cR^3b^3$. The remaining parts cost at most $Cb^3/R+o_P(b^3)$, because $P_n-\int g$ is $O_P(b^2+\sqrt{b/n})$ near $0$, and it grows only logarithmically in distance$/b$. The bin has length $o(1)$ by Lemma 1.
4. *The supremum is attained only by $[0,q_*]$.* Take a maximizing family and its last interval $[p,q]$. $\partial_q\Gamma=0$ gives $\int_p^q(y-p)(\frac12-h)=0$. As $\frac12-h$ changes sign once, from $+$ to $-$, and $(q-y)/(y-p)$ decreases, $\int_p^q(q-y)(\frac12-h)>0$, that is $\partial_p\Gamma<0$. So $p$ cannot move left: $p=0$, or an interval $[p',p]$ is adjacent, where $\frac12-h>0$. In the second case merging gains
$$
(q-p)\int_{p'}^p(y-p')(\tfrac12-h)+(p-p')\int_p^q(q-y)(\tfrac12-h)>0 .
$$
So there is one interval, it starts at $0$, and $q=q_*$.
5. *Compactness.* Bins shorter than $\varepsilon$ have $\sum|\Gamma|\le C_R\varepsilon^2$. There are at most $2R/\varepsilon$ others, and $\Gamma$ is continuous. So the long bins converge to the unique maximizer. The loss follows, since a bin costs at least $\int(f-\bar f)^2$. $\square$

This is unread by others. It explains the constant 0.094 found numerically in section 4 above. With it Theorem 3(b) holds with $c_f=0.0940f'(0)^2$, and with both ends added: $\liminf n^{2/3}\mathbb EL_f\ge C\int(f|f'|)^{2/3}+0.0940\,(f'(0)^2+f'(1)^2)\liminf n^{2/3}b^3$ for $f\in H^2[0,1]$. The note does not need it.

## S4. What I checked

**Theorem 5.**

* *Tilt.* $n\gamma^2b^3/f_0=1$, $\int\theta^2=\frac43K^3$, so the second moment is $\exp(C\lambda^2K^3)$, independent of $n$ and $x$. $\lambda K\gamma b/f_0=\lambda^2N^{-1/2}\to0$. $\theta$ is odd, so no mass is added. $\Pr(\mathcal E)\ge\Pr_\lambda(\mathcal E)^2e^{-C\lambda^2K^3}$. $\mathcal E_x$ is a property of the data ($f^\lambda$ is just a function), so it may be used under the original law.
* *$B$ does not depend on $\lambda$.* The noise of $g'$, $g$ and $\zeta$ has variance governed by $f^\lambda\le2f_0$ only. On $J$ the slope bias is $\lambda\gamma e^{-cK^2}\le\gamma$ with $K=\lambda$, and $|\varphi_b*f^\lambda-f^\lambda|$ is $o(\gamma b)$. For $\zeta$ this is right after issue 1.
* *Step 1.* $n(\lambda\gamma)^2b^3=\lambda^2f_0$. $Q$ always exists. Parts up to $b\log^2n$: $CB^2+C\lambda^2/K$. Longer parts beyond $x/2$: $Cf_0/\log n$. Parts that reach the centre: $C(b\log n+nb^4)/x\ll f_0$ needs $x\,n^{-1/3}\,\mathrm{polylog}\to0$, which is why $x\le n^{0.3}$. The final gain is $\ge f_0/n\ge n^{-1.6}$.
* *Drift.* $\ell=\lambda^{-2/3}b$ and the drift per unit of $\ell$ is exactly $B\lambda^{-1/3}$. The order of constants is sound: $B$ and $B_0,B_1,L_0,d,\rho,\gamma_*$ first, then $\lambda$. On a block of fixed length the drift tends to zero in sup norm and energy as $\lambda\to\infty$. In the guards a slope $\frac12$ is absorbed by a larger $L_0$: with slope $\frac32$ the bound in step 3 is $6\min(A_1,A_2)$ against $D/2\ge8\min(A_1,A_2)$ for $L_0\ge128$.
* *Blocks.* There are $c\lambda^{1/3}$ of them, each good with probability bounded below. So one is good with probability near one for large $\lambda$.
* *Step 5.* $\gamma/(nf_0^2)\asymp x^3/n$ up to logarithms, and the gain is $n^{-3}f_0^{-2}$ up to logarithms. By step 1 a bin holds crossings of one $x$ only. $m\ge\#\text{crossings}-2\,\#\text{pieces}$ and $n^{0.64}\ll n^{2/3}$.
* *Locality and sum.* $\mathcal E_x$ uses data within $b\log^2n+\varrho$. $\frac X{4Kb}\cdot\sqrt{nb}/X=\frac1{4K}\sqrt{n/b}$ per dyadic interval, and there are $0.29\log_2n$ of these. $\sqrt{n/b}=n^{2/3}(\log en)^{-a/2}$.
* *$a=2$.* The $c'n^{2/3}$ bins lie beyond $n^{0.01}-1$. A fixed bounded interval holds $(\kappa I(f)-\epsilon)n^{2/3}$ others by Theorem 4(a). The two sets are disjoint. So the count exceeds the oracle's by a fixed factor. Correct up to the wording in issue 4.
* *Cauchy and oracle.* $f=1/(\pi(1+x^2))$ is in $H^1$, bounded with bounded derivative, $f\asymp x^{-2}$, $|f'|\le Cx^{-3}$. The oracle count $\sim\kappa I(f)n^{2/3}$ is Theorem 1 of theorems.md (monotone tails, some moment). Both rules use all partitions of the line and the same sample.
* *Consistency.* The lower bound is the first term of (\*) in section 2 above, and agrees in direction with the simulated ratios.

**Theorem 4(c), remarks.** Borel–Cantelli for $\max|X_i|$. $O(\log n)$ occupied shells, $C\sqrt n+O(\log n)$ cells. Remark 1: $H\le1/n$ on the last cells, $\int H^2\le1/n$, $\int_{|x|\ge n}f^2\le C/n$. Remark 2: a staircase with total drop $D_j\le C2^{-j}$ and steep length $\theta_j=2^{-j/2}$ costs $(2^{-j}D_j)^{1/3}\theta_j^{2/3}$ and $D_j^2/\theta_j$, for any number of steps. Total variation at $n_k$ is at most $\frac{n_k}2\|f-f^{(k)}\|_1$.

**Theorem 3.** (b): the free block bound holds for every histogram, so nothing is needed at $\delta$. The two infima are over disjoint intervals and add. (c): if $n^{2/9}b\not\to0$, use a subsequence. Conversely the squared bias is $O(b^3)$.

**Theorem 2(b).** $\sup_{b\ge b_1}|\partial_yk_b|\le C\min(b_1^{-2},d^{-2})$, integral $C/b_1$, McDiarmid exponent $nb_1^2\ge n^{1/3}$. Bousquet with proxy $\sigma^2+2UE\le Cb_1^{-2}$. The null sets of Theorem 1 concern the sample only. So (P) and (D) uniformly in $b$ give the conclusion uniformly in $b$.

**Not the first bin.** $\Delta_g\ge c_\varepsilon b$ uniformly in $r\ge\varepsilon b$, by the dyadic Chebyshev bound. The gain at $z=\Delta_gx_0$ is $\Delta_g^2x_0(1+o(1))\gg n^{-5/3}$.

**Report A.** 1 ($B_n$ from points with strict inequality): settled. 2 (independent pilots): settled. 3 (quantifiers in 5(4), 8(b)): settled. 4 (tolerance term, spans of length at least 4): settled. 5: the second proof is included, but see issue 2. 6 (null sets, subsequences, outer probability): settled. 7 (letter $s$, where the insertions stop): settled.

## S5. The main theorem on $[0,1]$

| Part | Proved by | As stated? |
|---|---|---|
| 1 | Theorem 1(b), (c) with Theorem 2(a), (b) | Yes: almost surely, uniform in $b\in[b_1,b_2]$ and in all near-minimizers |
| 2 | Theorem 2(c) and the oracle constant (quoted, refereed) | Yes, for any near-minimizer |
| 3 | Theorem 3(c) | Yes. "$cn^{-1/5}$ gives count and contents" is part 1 |

## S6. Safe to use in a paper as they stand

All rest on the quoted refereed notes ($\kappa$, tube lemma, oracle risk). None of this is formalized.

* Main theorem on $[0,1]$, parts 1, 2, 3.
* Theorem 1, Theorem 2(a), (b), (c), Theorem 3(a), (b), (c).
* Both statements on the shape of the fit near the end.
* Theorem 4(a), (b), and 4(c) with the moment (one clause on $I(f)=\infty$, issue 5). Remark 1 and Remark 2.
* Theorem 5 as a statement, for the Cauchy with $0<a\le2$. Its proof needs the correction of (8.3) before it is printed.

**Not safe as theorems:** the grid statement for the count (sketch), (10.1) as an upper bound, the normal and $\alpha>1$ on the line, $a>2$ for the Cauchy, the rate $n^{-4/15}$, a universal $M_n$ under a moment. S3 is proved here but has had no second reader.

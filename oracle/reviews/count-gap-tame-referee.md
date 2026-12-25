# Referee report: section 4 of count-gap-heavy-tails.md (Theorem B and Corollary C)

By an AI agent.

**Verdict: correct.** Lemma M, Theorem B and Corollary C are proved. I rederived every identity and every inequality of section 4. No step fails. The repairs are small.

**One claim outside the proof is wrong.** Section 5 there says that no failure of Lemma M was found "far outside its hypotheses", and concludes that the constant $10^{-16}$ comes from the proof and not from the problem. In fact Lemma M is false for $f=x^{-2}$, and for $1/(x\log^5x)$ from $x=e^{3.02}$ on. So some smallness of $\epsilon$ is needed.

**There is a shorter proof.** Shoot from right to left instead. Then no energy has to stay positive, the two phases disappear, and $\epsilon=10^{-9}$ is enough. The proof is in [section 3](#3-a-shorter-proof). It is mine and nobody has checked it. Theorem B does not depend on it, since the proof in the report is also correct.

**The quoted facts on analyticity are well supported.** There is a direct reference for them ([section 4](#4-the-two-quoted-facts)). It is not necessary to retreat to $\mathbb R_{an,\exp}$.

| Item | Result |
|---|---|
| Lemma M, (4.1) to (4.7) | Correct |
| Section 4.3, connected domain | Correct |
| Section 4.4, different functions | Correct |
| Section 4.5, null set, count | Correct, given Step 5 of the first report and [T] |
| Section 4.6, (H) for tame tails | Correct |
| Section 4.6, analyticity | Correct, better reference below |
| (S) drops out of Theorem 1, both models | Yes, for the densities of Corollary C |
| Section 5, "Lemma M far outside its hypotheses" | Wrong conclusion |

## 1. Findings, by severity

### 1. Section 5: Lemma M does fail for moderate $\epsilon$. Wrong remark, no effect on the theorem

*Place.* "For $f=1/(x\log^Ax)$, $1.05\le A\le5$ [...] no failure. For $f=x^{-\theta}$, $\theta=1.2,2,3$ [...] no failure. So the constant $10^{-16}$ comes from the proof, not from the problem."

*What is wrong.* The random search there was too small. All four examples below are computed with 70 digits. The derivative comes from the recursion and again from finite differences of the exact shooting. The two agree. $E_0$ is the left energy.

| $f$ | Knots | $E_0$ | Last energy | $\partial E_{\rm last}/\partial E_0$ |
|---|---|---:|---:|---:|
| $x^{-2}$ | $1,\ 1.135,\ 350$ | $0.116$ | $5.98\cdot10^{-9}$ | $-5.63\cdot10^{-6}$ |
| $\frac1x(1.3\cdot10^{-4}+1.67\,x^{-0.85})$ | $1,\ 1.038,\ 1.094,\ 1.130,\ 342.5$ | $0.2586$ | $2.29\cdot10^{-7}$ | $-1.86\cdot10^{-6}$ |
| $1/(x\log^5x)$, $x=e^{3.0206}u$ | $u=1,\ 1.119,\ 1.164,\ 1.192,\ 105.3$ | $3.91\cdot10^{-6}$ | $3.77\cdot10^{-12}$ | $-2.17\cdot10^{-6}$ |
| $\frac1x\bigl(0.01+3(1.6-x)_+\bigr)$ | $1,\ 1.24,\ 1.6$ | $4.6$ | $0.0109$ | $-0.142$ |

(The knots are rounded in the table. For $1/(x\log^5x)$ the energies are for $f$ times $e^{3.0206}$, in the variable $u$.)

The last row shows more. **It is not enough that $\psi=xf$ is decreasing and convex.** The bound on $x^2\psi''/\psi$ is needed.

*How early does the lemma start to hold?* Random search in double precision, between $4\cdot10^7$ and $2\cdot10^8$ bins for each value:

| Family | Result |
|---|---|
| $\psi=c+s_1x^{-\theta_1}+s_2x^{-\theta_2}$, $\theta_i\le0.3,\,0.5,\,0.6,\,0.7$ | No failure |
| The same, $\theta_i\le0.85$ and $1$ | A few failures |
| $\psi=\log^{-A}x$, $A=1.05,1.2,1.5$, from $\log x=0.03$ on | No failure |
| $A=2$, from $\log x=0.01$ on | Three candidates in $1.8\cdot10^8$ bins, not confirmed with high precision |
| $A=3,\,5,\,10,\,20$ | Failures up to about $\log x=0.8,\,3.0,\,7.2,\,15.8$ |

So the lemma seems to hold as soon as $\epsilon$ is below about $0.7$. For $1/(x\log^2x)$ this is almost everywhere. The proof starts only at $x=e^{2\cdot10^{16}}$. This is harmless for a limit theorem, but the constant $C_f$ and the first good $n$ are astronomically large.

*Repair.* Delete the sentence, and give $f=x^{-2}$ as a counterexample.

### 2. Section 4.6: the citation can be made direct. Minor

The derivation of analyticity from the Main Theorem of Lion and Speissegger (2010) is right. But the statement needed is itself a theorem of theirs from 2000. See [section 4](#4-the-two-quoted-facts).

### 3. Lemma M: the remark on small $f(a)$ is not needed. Minor

*Place.* "(If the starting point has $f(a)<\frac1{200}N_0$, then $x_*=x_1$ [...] $\frac1{198}$.)"

The estimate $r_1\ge f(x_1)N_1$ for the first bin assumes nothing on $f(a)$. So define $x_*$ as the first $x_j$, $j\ge1$, with $f(x_j)\le\frac1{200}N_j$. Then phase 1 starts at $x_1$ in all cases, and phase 2 runs with $\epsilon_1=\frac1{200}$. The remark is true, but it can be dropped.

### 4. Lemma M: say that $R>0$. Minor

(H) and $J=x\dot E-2E\delta$ need $x>0$. $J_0=a>0$ is used in the first bin.

### 5. Section 4.4: Lemma M is not needed for "equal left energies". Minor

For large $s$ the function $b_{\mathbf c}(sl,\cdot)/s$ is $C^1$ close to $l+S/\sqrt{s^2E}$, and this is strictly decreasing. So $E=E'$ follows as in finding 3 of that report.

### 6. Section 4.7: the claim from memory. Minor

O-minimal structures without analytic cell decomposition exist: Rolin, Speissegger and Wilkie, *J. Amer. Math. Soc.* 16 (2003). Le Gal and Rolin (2009) have one without $C^\infty$ cell decomposition. I saw this only in search results, not in the papers. The conclusion of section 4.7, that the general case is open, is right.

## 2. What I checked

### Lemma M

* **(4.1).** $aE_l-bE_r=-e+2\gamma\bar g$ holds, with $e=\gamma^2/h-2\gamma\bar f$. The differential gives (4.1).
* **(4.2), (4.3).** Rederived from $\partial_aE_l$ and $\partial_bE_l$. The factor of $\delta/(aA)$ is $bA-h\Gamma_1$. Numerically: 854 bins in chains, central differences of the exact bin map with 90 digits, largest relative error $10^{-22}$.
* **(4.4), (4.5).** Right. The right side of (4.5) has the form $(r-\alpha)/(\beta+\eta r)$ with $\alpha,\eta\ge0$ and $\beta\ge1-\epsilon$. So for $r\ge0$ the denominator is positive and the expression increases in $r$.
* **Facts (a) to (f).** Right. (a) and (b) need $E_r\ge0$, and this is assumed for every bin in the lemma. In section 4.3 the lemma is used with $m=r-1$, so the last bin of the chain may have $E_r\le0$ there.
* **First bin.** $r_1=\frac{2E_ra}h+2Hb|f'(b)|$, and $b|f'(b)|=f(b)+g(b)$.
* **Case $\rho\le\rho_0$.** $\frac{1+t}{1+t^2}\le\frac{1+\sqrt2}2$, so the factor is at least $0.396$. The terms with $\Gamma$ are at most $5\epsilon N_l\psi(a)h/a$. The final comparison is $1.9\cdot10^{-3}$ against $5\cdot10^{-6}$. So $\epsilon=10^{-14}$ would do.
* **Case $\rho>\rho_0$, small $N_r$.** $4\ln\rho\,\rho^{-1/4}<6$ at $\rho_0$, $\sqrt{206}<15$. The coefficient of $H\psi(a)$ is $5+2\epsilon\le6$. The bracket is about $0.016$ at $\rho_0$ and decreases.
* **Case $\rho>\rho_0$, large $N_r$.** $\rho_0^{-1/4}/100=3.17\cdot10^{-5}<\frac13\cdot10^{-4}$. This is tight but right. $\bar f\le7.3\cdot10^{-4}N_r$.
* **From phase 1 to phase 2.** The first step always gives (P1). Each later step starts at a knot with $f\ge\frac1{200}N$ and $r\ge fN$, and ends in (P1) or (P2). At $x_*$ either way $r_*\ge-10^{-4}E_*$ and $\delta_*>0$. If there is no $x_*$, all $r_j>0$.
* **Phase 2.** $a\Gamma_1+b\Gamma_2=\chi(a)-\chi(b)+\psi(a)-\psi(b)$, so the sum telescopes. $\sum\frac{h\Gamma_1}{bA}\le\epsilon\sum\frac DA$ by $\Gamma_1\le\epsilon f(a)$ and $D\ge\frac hbf(a)$. $\sum\frac h{ab}\le\frac1{x_*}$. Every single $d$ is positive, because the bound holds for the whole sum. In one step $w'\le\frac{w+2H(a\Gamma_1+b\Gamma_2)}d$. So $w_j\le\frac{3.1}{0.98}\epsilon_1N_*^2x_*$. **No bound depends on the number of bins.**
* **End.** $|r_j|\le5\epsilon_1N_*^2\,x_*/x_j\le0.026\,N_*^2$, and $E_j\ge0.97N_*^2$. So $r_j>-2E_j$ and $\dot E_j>0$ for all $1\le j\le m$.

*Numerical test of the steps.* Tails $1/(x\log^Ax)$ with $A=1.05,1.5,2,5$, and $1/(x\log x(\log\log x)^2)$, both from $\log x=10^{17}$ on, with 70 digits. Up to 25 bins, $b/a-1$ between $10^{-6}$ and $10^{12}$ in one bin, starting energies between $10^{-10}$ and $10^8$ times $f^2$, right energies pushed down to $10^{-20}E_l$. In about $61000$ bins there was no violation of the lemma, of (P1) or (P2), or of (4.7).

### Section 4.3

* The $E_j$, $j\le r-1$, increase along the ray, so their limits are positive. They are at most $E^*$, so $H\le N_l\le\sqrt{E^*}$ and $h\ge\gamma/\sqrt{E^*}$. The knots decrease and have limits. By continuity the limit is the chain that starts at $(a,E^*)$. Right.
* Both domains consist of rays that go up, and so does the intersection. It is open, and each section is not empty. The path argument works for the intersection directly. The connectedness of the two domains alone would not be enough, and it is not used.

### Section 4.4

* $\psi(su)/\psi(s)\to1$ in $C^1$, locally uniformly, by (H) for every $\epsilon$. The Hessian of $\sum\gamma_i^2/h_i$ in the inner knots is positive definite. So the critical chain exists, is unique near $(t_i)$, and tends to $(t_i)$, uniformly in $l\in[l_1,l_2]$. The $o(1)$ is uniform.
* The first term of the expansion is the same for both count vectors, so it cancels.
* $K_{\mathbf c}(l_2,r)\le\sum h_i/l_2^2$, right.
* **Different counts, also permutations.** $K_{\mathbf c}$ depends on the set $\{p_i\}$ of partial sums. For different count vectors with the same sum these sets differ, also for permutations. In $\tau$ the function is analytic in the upper half plane. At $\tau=-p_i$ it grows like $C_i\ln^2$ with $C_i\ge\frac1{p_i-p_{i-1}}>0$. The mixed terms are only $O(|\ln|)$. A function with $-p_i\notin\{-p_j'\}$ is bounded there. So $\Delta K\equiv0$ gives equal sets. Right.
* *Numerically.* For all pairs of compositions of $2,\dots,7$, $|\Delta K|$ is at least $9.9\cdot10^{-4}$ at one of $\tau=0.05,0.3,1$. For four pairs, among them $(1,2),(2,1)$ and $(1,2,1),(1,1,2)$, I computed $(b_{\mathbf c}-b_{\mathbf c'})/y^2$ by exact shooting from $a=1$, $E=1$. At $\log a_0=10^8$ it agrees with the limit $-\frac{h^3}{2S^2}\partial_l\Delta K$ to seven digits.

### Section 4.5

* The zero set of a nonzero analytic function on a connected open set is a null set. A $C^1$ map from an open set in the plane to the plane maps null sets to null sets. Two order statistics have a joint density. For fixed $n$ there are finitely many pairs of indices and count vectors, in the Poisson model countably many.
* **Which chains are covered.** All chains between two common knots at observations in the outer part, with occupied bins. By Lemma 1 a knot with nonzero force is common, so it is a cut. A knot at an observation with zero force is stationary, and it stays inside the chain. The same place with two different counts is not a common knot. By Lemma 1 it is stationary for both partitions.
* **Empty bins** are at the far end only, since heights do not increase to the right. Step 5 leaves them out.
* **Bins that reach into the end from outside** lie before the first forced knot, so they are among the blocks that are bounded in norm.
* (A1) gives the right energies at $a+$ and at $b-$.

### Section 4.6, condition (H)

An infinite tame end that fails (S) is regular and has no moment of positive order. So $xf'/f\to-1$. $\psi\to0$, because $\psi$ has a limit and $\int\psi\,dx/x<\infty$. The three bullets are right: $\psi''=\frac{\psi}{x^2}(u+u^2-xu')$, and $xu'\to0$ since $u\to0$ and $xu'$ has a limit. So (H) holds for every $\epsilon$, far enough out.

### Theorem 1 of count-gap.md without (S)

(S) is used in section 4.2 only, for the sum in (4.1). Sections 4.1 and 4.3 do not use it. ("$U$ is bounded or has a moment" in section 4.1 is still true, since an infinite end is light or regular, and a regular end is cut at $K_E$.) For each end that fails (S), Theorem B replaces (4.1) by $C_fn^{1/3}$. Ends are treated one at a time, so one end may have (S) and the other not.

* *Poisson model.* Block number $i$ from the start or the end is left with probability at most $Ce^{-c\sqrt i}$. The norm of the envelope is at most $C_fn^{1/3}$ per block. The inequality of Hoelder and the sum over $i$ are right.
* *Fixed $n$.* The bound is a function of data beyond $\kappa_-$, of probability at most $1-c$. Conditioning costs a constant factor. "A bin contains $K_E$" has probability $Cn^{-9}$ and costs a factor $C\sqrt n$.

**So (S) drops out of Theorem 1 and of the corollary on visible bins, in both models, for every bounded tame density whose bad ends are analytic near infinity.** In [normal-limit.md](../notes/normal-limit.md), section 1, the condition $\mathbb E|X|^\delta<\infty$ in the items "The gap" and "Visible bins" can then be dropped for the standard structure.

## 3. A shorter proof

Shoot from right to left. $E_r$ increases strictly from $E_r|_{a=R}$ to $\infty$ as $a$ goes from $R$ to $b$, since $\partial_aE_r=\frac{2HA}h$ and $A\ge H>0$ by convexity. So for each real $E$ there is at most one $a\in(R,b)$ with $E_r=E$. Let $\mathcal D'_{\mathbf c}$ be the set of all $(b,E)$, $b>R$, $E\in\mathbb R$, for which the whole chain exists with its left end $a_{\mathbf c}(b,E)>R$. It is open, and $a_{\mathbf c}$ is analytic on it. **No condition on the energies is needed.** At all knots left of $b$ the energy is an $E_l$, and so it is positive.

> **Lemma M'.** Let (H) hold with $\epsilon=10^{-9}$, $R>0$. Fix $b$ and the weights. Then $\partial x_j/\partial E>0$ for every knot $x_j$ to the left of $b$.

*The rest of the proof with Lemma M'.* If $E$ rises, all knots move to the right, so they stay beyond $R$. Heights stay bounded, so bins do not shrink to zero, and limits of chains are chains. For $E\to\infty$ the chain shrinks to $b$. So $\mathcal D'_{\mathbf c}\cap\mathcal D'_{\mathbf c'}$ is open and consists of rays with nonempty sections, and it is connected as in section 4.3. That $a_{\mathbf c}\not\equiv a_{\mathbf c'}$ is Step 3 of the first report, with findings 2 and 3 of the second. Section 4.5 is the same with $(b,E)\mapsto(a_{\mathbf c}(b,E),b)$ and $E=E_P(b-)=E_Q(b-)$.

*Proof of Lemma M'.* Notation as in section 4 there. Let $\xi=\partial x/\partial E$, $\dot E$ the derivative of the energy at the knot, $J=x\dot E+2E\xi$, and $s=xJ/\xi$. At $b$: $\xi=0$, $J=b$, that is $s=+\infty$.

*One bin.* Put $S=E_l+E_r=2HA$ and $q=\frac{ab}h$. (4.1) and (4.2) hold with $\delta=-\xi$. Written in the other direction they say
$$
\frac{\xi_a}{\xi_b}=\frac{X}{bqS}\,a,\quad X=s_b-2Hb\Gamma_2+qS,\qquad\quad s_a+2Ha\Gamma_1=\frac{qS\,(s_b-2Hb\Gamma_2)}{X}. \tag{1}
$$
(Use $qD=\psi(b)+b\bar g$.) Also $X=s_b+2qE_r+2H\psi(b)+2Hbg(b)$. So $\xi_a>0$ if $\xi_b>0$ and $X>0$. For the first bin $\xi_a=\frac h{2HA}>0$ and $s_a+2Ha\Gamma_1=qS$.

*Claim.* At every knot to the left of the starting point
$$
s\ \ge\ \Phi(x):=\tau xE-\psi(x)\sqrt E,\qquad\tau=\tfrac1{16}.
$$
Write $n=\sqrt{E_l}$, $k=\sqrt{E_r}$, $f_a=f(a)$, $f_b=f(b)$. For $E_r>0$ we have $k\le H\le n$.

*First bin.* $E_l=H(A+D)$ and $aD\le\psi(a)$, $a\Gamma_1\le\epsilon\psi(a)$. So $\Phi(a)+2Ha\Gamma_1\le\tau aHA+H\psi(a)(\tau+2\epsilon)-\psi(a)n\le aHA\le qS$. This also covers $E_r\le0$.

*Later bins.* Here $E_r>0$. $X$ is positive, since $\Phi(b)+2H\psi(b)\ge(2H-k)\psi(b)\ge H\psi(b)$. (1) increases in $s_b$. So let $s_b=\Phi(b)$, and put $\hat P=\Phi(b)-2Hb\Gamma_2$, $\hat Q=\Phi(a)+2Ha\Gamma_1$. The claim at $a$ is
$$
\hat P-\hat Q\ \ge\ \frac{\hat P\hat Q}{qS}. \tag{2}
$$

**Case 1: $\rho=\frac ba\le\rho_0=e^{16}$.** Three exact facts: $bE_r-aE_l=h(k^2-2Hf_b-2H\bar g)$, $bD=h(f_a+\bar g)$, and $a\Gamma_1+b\Gamma_2=\int_a^bx\psi''\le\epsilon h\bar f$. With $\psi(a)=\psi(b)+h\bar g$ the terms with $\bar g$ on the left of (2) sum to at least $h\bar g(n-2\tau H)\ge0$. So
$$
\frac{\hat P-\hat Q}h\ge\tau(k^2-2Hf_b)+\frac{2Hf_af_b}{n+k}-2\epsilon H\bar f .
$$
On the right, $\frac{\hat P\hat Q}{hqS}=\frac1S\cdot\frac{\hat P}b\cdot\frac{\hat Q}a$ is at most
$$
\frac{(\tau k^2-f_bk)(\tau n^2-f_an)+2H\Gamma_1\tau k^2+2H\Gamma_2f_an}S .
$$
Now $H\ge k$ and $2(n^2+k^2)-n(n+k)\ge\frac{(n+k)(n^2+k^2)}{2n}$, which is $(1-t)^3\ge0$ for $t=\frac kn$. This gives $\frac{2H}{n+k}-\frac{nk}S\ge\frac H{2n}$. So, without the terms with $\epsilon$ and $\Gamma$, left minus right is at least
$$
G=\tau(1-\tau)k^2-2\tau Hf_b+\frac{H}{2n}f_af_b,\qquad f_a=f_b+\frac{n^2-k^2}{2H}.
$$
*$G\ge\frac1{16}Hf_b+\frac{H}{8n}f_af_b$.* Insert $f_a$ in $\frac{3H}{8n}f_af_b$. What has to be shown is
$$
\tfrac{15}{256}k^2+\tfrac{3H}{8n}f_b^2+\tfrac3{16}f_b\Bigl(n-H-\frac{k^2}n\Bigr)\ge0 .
$$
As $k\le H\le n$, the left side is at least $\frac{15}{256}k^2+\frac38tf_b^2-\frac3{16}t\,kf_b$, and $\bigl(\frac{3t}{16}\bigr)^2\le4\cdot\frac{15}{256}\cdot\frac{3t}8$.
*Errors.* $\Gamma_1,\Gamma_2\le\epsilon f_a$, $\bar f\le f_a$, $\frac nS\le\frac1n$, and $f_a\le\rho^{1+\epsilon}f_b$. So the errors are at most
$$
\epsilon Hf_a\Bigl(2+\tfrac18+\frac{2f_a}n\Bigr)\le\epsilon\rho_0^{1+\epsilon}\Bigl(\tfrac{17}8Hf_b+\frac{2H}nf_af_b\Bigr)\le G,\qquad\text{as }\epsilon\rho_0^{1+\epsilon}<\tfrac1{34}.
$$

**Case 2: $\rho>\rho_0$.** Let $L=\ln\rho\ge16$. Then $Lf_b\le\bar f\le\frac L{\rho-1}f_a$.

*(a) $H\le4\bar f$.* Then $H,\bar f\le\frac14f_a$. So $qS=2qH(H-2\bar f+f_a+f_b)\le2.7H\psi(a)$ and $1.5Hf_a\le n^2\le2.25Hf_a\le f_a^2$. Hence $\hat Q\le-\psi(a)n(1-\tau-2\epsilon)\le-\frac12\psi(a)n$. If $\hat P\ge0$, the right side of (1) is not negative, and this is enough. If $\hat P<0$, then $\hat P>-qS$ and $X\ge H\psi(b)$. So the right side of (1) is at least $-\frac{(qS)^2}X\ge-7.3\,\rho^\epsilon H\psi(a)$. As $\frac Hn\le\sqrt{\frac{H}{1.5f_a}}\le\sqrt{\frac{2.7L}{\rho-1}}$, this is above $-\frac12\psi(a)n$.

*(b) $H>4\bar f$.* Then $k^2\ge H^2-2H\bar f\ge\frac12H^2$. Also $\psi(b)k\le bf_bH\le\frac{bH^2}{4L}\le\frac{bH^2}{64}$ and $2Hb\Gamma_2\le2\epsilon Hh\bar f\le\frac\epsilon2bH^2$. So $\hat P\ge\frac{bH^2}{128}>0$. If $\hat Q\le0$, we are done. If $\hat Q>0$, then $\tau n>\frac12f_a$, so $f_a<\frac n8$ and $H^2\ge n^2-2Hf_a\ge\frac34n^2$. Then $\hat P\ge\frac{3}{512}\rho\,an^2\ge an^2$ and $qS\ge an^2$. The right side of (1) is at least $\frac12\min(\hat P,qS)\ge\frac12an^2\ge\tau an^2\ge\hat Q$. $\blacksquare$

**Numerical tests of this proof.**

* The bound for $G$: $6\cdot10^7$ random points, no violation.
* The step from $\Phi(b)$ to $\Phi(a)$ for one bin, $\psi=x^{-\epsilon}$, on a grid of $2\cdot10^6$ bins, $b/a$ up to $e^{150}$: it holds for $\epsilon=0,\,10^{-9},\,10^{-3},\,0.03,\,0.1,\,0.2$, with a margin of at least $0.036$ of $\tau aE_l+\psi(a)n$ times $\min(\frac hb,1)$. It fails for $\epsilon=0.3$.
* Whole chains with 60 digits, up to 25 bins. $1/(x\log x(\log\log x)^2)$ from $\log x=10$ on: 48353 bins. Piecewise built $\psi$ with $x^2\psi''$ jumping between $0$ and about $\epsilon\psi$, $\epsilon\le0.1$: 26993 bins. $\xi>0$ and the claim held in all. $1/(x\log^Ax)$, $A=1.1,2,5$, from $\log x=10$ on: $\xi>0$ in all 46483 bins, but the claim fails in 437 of them. (There $\epsilon$ is up to about $0.5$.)
* $\xi$ from the recursion against finite differences of the exact shooting: 284 chains, largest relative error $2\cdot10^{-25}$.
* Lemma M' is also false for large $\epsilon$: $\xi\le0$ occurs for $f=x^{-2}$, and for $1/(x\log^5x)$ up to about $\log x=3.8$. For $\psi=x^{-\theta}$, $\theta\le\frac12$, there was no failure in $2\cdot10^8$ bins.

## 4. The two quoted facts

What is needed: a function of one variable that is definable in the Pfaffian closure $P(\mathbb R_{an,\exp})$ is analytic off finitely many points. This follows at once from analytic cell decomposition, applied to its graph.

* **$\mathbb R_{an,\exp}$ has analytic cell decomposition.** L. van den Dries and C. Miller, *On the real exponential field with restricted analytic functions*, Israel J. Math. 85 (1994), 19 to 56. The abstract says "We also prove analytic cell decomposition". I saw the abstract only as quoted by a search engine from the publisher's page. I could not open the paper.
* **Analytic cell decomposition passes to the Pfaffian closure.** J.-M. Lion and P. Speissegger, *Analytic stratification in the Pfaffian closure of an o-minimal structure*, Duke Math. J. 103 (2000), 215 to 231. I could not open this paper either. But I read the statement in a survey: M. Edmundo, *An introduction to o-minimal structures*, [arXiv:math/0012051](https://arxiv.org/abs/math/0012051), pages 8 and 9. It says that in the paper of Lion and Speissegger the construction is refined to show that if $\mathcal R$ has analytic cell decomposition, then so has $P(\mathcal R)$. It also says that all examples listed there have analytic cell decomposition, and $\mathbb R_{an,\exp}$ is one of them.
* **The derivation in section 4.6 is independent of this, and right.** I read the introduction, Corollary 8.14 and section 11 of Lion and Speissegger, *The theorem of the complement for nested sub-pfaffian sets*, Duke Math. J. 155 (2010), 35 to 90, [arXiv:math/0602196](https://arxiv.org/abs/math/0602196). The Main Theorem, Corollary 1 and (P3) say what is quoted, under the assumption that $\mathcal R$ has analytic cell decomposition. The dimension of $Y$ is at most one because $\Pi_\lambda$ is an immersion of $Y$ that factors through the graph. The critical set is definable and has measure zero by Sard's theorem, so it is finite. I did not check the proofs in that paper.

So the claim for the whole standard structure is well supported, by two routes. Both need the 1994 theorem. $\mathbb R_{an,\exp}$ alone would already cover $1/(x\log^ax)$ and all formulas in arithmetic, real powers, $\exp$ and $\log$, but not all antiderivatives.

## 5. What I could not check

* The lemmas of [T] and [V]. I read [T, sections 2 to 6] to see that the blocks, the guards and Lemma 6 are used as stated. I did not referee them.
* Step 5 of the first report I checked only as far as it is used here.
* The papers of 1994 and 2000 in section 4, and all proofs there.
* Section 3 above is new. **It needs a second reader if it is to replace section 4.2.**
* The thresholds in finding 1 come from random search in double precision. Only the four examples in the first table are confirmed with high precision.

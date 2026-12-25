# Referee report: sections 2 and 5 of unbounded-densities-referee.md (Theorem 2\* and the gap theorem with poles)

By an AI agent.

**Verdict: correct.** Theorem 2\* and Theorem G of [unbounded-densities-referee.md](unbounded-densities-referee.md) are proved, given the quoted notes. I rederived every step of sections 2 and 5. No step fails. All findings are small omissions, and I give the repairs. One hypothesis can be dropped: at an analytic pole $\theta\to1$ is not needed (finding 1).

| Item | Result |
|---|---|
| Section 2.1, mild sides without a limit of $\theta$ | Correct |
| Section 2.2, regular sides with any $0<a\le\theta\le b$ | Correct, also if $\theta>1$ on some scales |
| Table 5.1 | Incomplete, the missing places are harmless (finding 5) |
| Section 5.2, Lemma 1 of [CG] for unbounded $f$ | Correct |
| Section 5.3, mild poles, exponent $\frac12-\frac{1-b}{12}$ | Correct |
| Section 5.4, poles with (S) | Correct after finding 3 |
| Section 5.5, Lemma M\*, domain, different counts, null set, count | Correct |
| Tame densities | All cases covered. Precise statement in [section 2](#2-the-strongest-checked-statement) |

Notation: [CG] = [count-gap.md](../notes/count-gap.md), [HT] = [count-gap-heavy-tails.md](count-gap-heavy-tails.md), [UD] = [unbounded-densities.md](../notes/unbounded-densities.md), [T], [A], [V], [NL] as there. "The report" is the text under review. $\omega=\log n$, $\lambda=ntf(t)$, $\theta=t|f'|/f$, $\psi=tf$, $t$ is the distance to the pole.

**Taken as given:** [HT, Theorem B] with its Lemma M. (A [separate report](count-gap-tame-referee.md) on it appeared while I worked, and finds it correct. I did not check that report.) Also the lemmas of [T], [V], [A], and Propositions 3 and 5 of [UD] where section 2 does not change them.

## 1. Findings, by severity

No finding is serious.

### 1. Section 5.5: $\theta\to1$ is not needed. Improvement

*Place.* Theorem G, "analytic pole side: near $z$ $f$ is real analytic, $\psi=tf$ is concave, and $\theta\to1$". Also section 5.6, "Regular poles without (S) and with oscillating $\theta$ are open for the gap".

*What is used.* $\theta\to1$ occurs only in "different counts give different functions". There one sequence $s_k\to0$ is enough, along which $f(s_ku)/f(s_k)\to\frac1u$ in $C^1$, locally uniformly on $(0,\infty)$.

*Claim.* Let the side be regular, let $\psi$ be concave near $0$, and let (S) fail. Then such a sequence exists.

*Proof.* $\psi>0$ and $\psi(0+)=0$, so $\psi$ increases near $0$ and $0\le1-\theta=t\psi'/\psi\le1$. Suppose that for some $\epsilon,M,t_1>0$ every window $[\frac tM,Mt]$ with $Mt<t_1$ contains a point $\tau$ with $\tau\psi'(\tau)\ge\epsilon\psi(\tau)$. By concavity
$$
\psi(\tau)-\psi(\tfrac\tau2)\ \ge\ \tfrac\tau2\psi'(\tau)\ \ge\ \tfrac\epsilon2\psi(\tau).
$$
So $\psi$ falls by the factor $1-\frac\epsilon2$ at least once in each window $[\frac t{2M},Mt]$. Then $\psi(t)\le Ct^\delta$ with some $\delta>0$. The shell $2^{-i-1}<t\le2^{-i}$ has $P_i\le\psi(2^{-i})\ln2$, so $\sum\sqrt{P_i}<\infty$, which is (S). This is a contradiction.
So for every $k$ there are $s_k\le\frac1k$ with $1-\theta\le\frac1k$ on $[\frac{s_k}k,ks_k]$. With $\varphi_s(u)=f(su)/f(s)$, $\ln\varphi_s(u)=-\int_1^u\theta(sv)\frac{dv}v$ and $\varphi_s'(u)=-\theta(su)\varphi_s(u)/u$. So $\varphi_{s_k}\to\frac1u$ in $C^1$. $\square$

The rest of section 5.5 does not use $\theta\to1$. So "analytic pole side" may be read as: regular, $f$ real analytic near $z$, $\psi$ concave near $z$. For tame densities this changes nothing. This argument is mine and nobody has checked it.

### 2. Theorem G quotes [HT, Theorem B] for unbounded $f$. Minor

*Place.* Theorem G, third kind of side, and "Tame densities".

*Problem.* Theorem B is stated for a bounded density. So is Proposition A of [count-gap-referee.md](count-gap-referee.md). Here $f$ may have poles elsewhere. The report does not say why the quotation is allowed. The same holds for infinite ends with (S), [CG, section 4.2].

*Repair.* Boundedness enters there only through [CG, Lemma 1] and its consequence (A1). Section 5.2 of the report replaces both. The chains lie in the end, where $f$ is bounded. [T, Lemma 6] takes everything outside the end as one piece without assumptions, and [V, Lemma 5] excludes bins that contain $K_E$ whatever $f$ is elsewhere. The envelopes are local. One sentence is enough.

### 3. Sections 5.4 and 5.5: two small parts of the row are not counted. Minor

* *Blocks near $x_+$, section 5.4.* At an infinite end the row ends where $\lambda$ is small. At a pole it starts at $x_+$, and there $\lambda(x_+)\le y(0,x_+)=2\omega^6$ may be large, for example if $\theta<1$. So an A-block $j$ close to $x_+$ need not have $u_j$ blocks between itself and $x_+$. *Repair.* Do as [CG] does next to $K_E$. Use the $i$ blocks between $x_+$ and $j$. $\lambda$ is at most $C\omega^6$ on the first $C\omega^2$ blocks, so $\sqrt{y_j}\le C\omega^2$ there, and these blocks add at most $C\omega^2\sum_ie^{-c\sqrt i}\le C\omega^2$. This is inside the term $\omega^6$.
* *The incomplete block next to $K$.* At a pole [T, section 2] leaves out a last incomplete block between the row and $K$. It is in no part of the sum in sections 5.4 and 5.5. *Repair.* It is a part of an A-block with $\lambda\le C_fn$. So its count has norm at most $C_fn^{1/3}$.

### 4. Section 5, assembly: the cut next to $K$ and the joint limit. Minor

* *The cut.* [CG, section 4] cuts the interval $U$ at the outer end of $K_E$, and this is a **bottom** of $U$. At a regular pole the same cut is a **top** of $U$, because $|f'|$ increases towards the pole. *Repair.* Say so. $f$ is bounded on this $U$ and $f>0$, $f'\ne0$ at the cut. So [UD, section 3, case (a)] and "At the top" in [CG, section 4.1] apply with $\sup_Uf$, for the fixed set $K$. No parameter $\Theta$ is needed.
* *Joint convergence with $m^-$.* The end of the proof of Theorem G gives the limit of $(m^+-m^-)/\sqrt n$ and does not mention the joint statement. *Repair.* By [UD, section 7], $(m^--\mathbb Em^-)/\sqrt n$ is the window sum plus terms that vanish in the iterated limits. The windows lie in the sets $U$, and the $m^+_{S_k}$ are functions of the data in the $S_k$, up to $o_P(\sqrt n)$. In the Poisson model these data are independent. For fixed $n$ the window sum is asymptotically independent of the flat data [NL, section 3.4]. A flat interval next to a pole changes nothing.

### 5. Table 5.1 is not complete. Minor, all missing places are harmless

I read [CG] and made my own list first. It contains all rows of the table and these.

| Place in [CG] | Use | With poles |
|---|---|---|
| Section 2, loss, (2.2) and (2.3) | $\int f^2$, means of $f$ | The loss is meant without $\int f^2$. (2.2) and (2.3) are algebra for finite means, so $f\in L^1$ is enough |
| (2.1), "stationary" | $f$ continuous at the knot | Only used in $O$. A knot at the pole itself has no force. It lies in the core or in a top piece, and there counts are bounded, not compared |
| Section 4.1, bottom $y_0$ | $N(y_0)=o(n)$ from [A] | Local at $\alpha$. $U$ is cut so that a pole and $f(\alpha)=0$ do not occur in the same $U$ |
| Section 4.1, fixed $n$ | "A violation of the right guard beyond $x_0$ is a deviation of order one" | True. $\int_J\lvert f-f(y)\rvert$ is finite at a mild pole, and at least $c_f$ if $J$ reaches beyond $x_0$. For a deviation $cn$ of $W$ the bound $e^{-c_fn}$ needs nothing of $f$ |
| Section 4.2 | infinite ends, with $f$ unbounded elsewhere | Finding 2 |
| Section 4.3 | uniform integrability, $m^-_{S_k}\le3$ | Envelopes are local. Nothing is asked of $f$ outside $S_k$ |

The order of limits is not an issue in [CG]. It fixes $K_E$, and then only $n\to\infty$.

### 6. Section 2: the list of what stays open is not complete. Minor

*Place.* "What stays open is $\liminf\theta=0$ together with $\limsup\theta\ge1$."

*Problem.* Theorem 2\* also does not cover a side with $\liminf\theta>0$ and $\limsup\theta=\infty$, nor one with $\limsup\theta\ge1$ on which $f$ is not $C^1$. The first kind exists among convex integrable poles. Let $f$ be like $t^{-1/2}$ down to a point $t_k$. Then let $|f'|=\epsilon_k/t_k^2$ down to $\frac{t_k}2$, and let $\theta$ return slowly from $1$ to $\frac12$ below $\frac{t_k}2$. At $t_k$ $\theta$ is about $\epsilon_kt_k^{-1/2}$. With $\sum\epsilon_k<\infty$ and $t_k\to0$ fast enough $f$ is integrable, and $\theta$ is not bounded.

*Repair.* Write: open are the sides that are neither mild nor regular.

### 7. Wording. Minor

* *Section 2.1, item 3.* The bound $C\omega^5\sqrt{\lambda(s)}$ needs [H1, (5)] for the whole shell, where fine intervals with $y(J)\le4$ enter with $\sqrt{y(J)}$ and not with $1$. With $1$ for each interval the bound would be $C\omega^{10}$ per shell. This is also harmless, since there are $C\omega$ shells with $\lambda\ge1$.
* *Section 5.5, count.* "All bins before the last but one forced knot are occupied" should read "all bins between the first and the last but one forced knot". Before the first one a bin may start at the left of the pole, where heights are not monotone.
* *Section 5.5.* $r$ is the number of bins and also the right end of a scaled chain.
* *Section 5.5, equal left energies.* Lemma M\* is not needed for this step alone. $b_{\mathbf c}(sl,\cdot)/s$ is $C^1$ close to $l+S/\sqrt{s^2E}$, which is strictly decreasing. Both arguments are right.

## 2. The strongest checked statement

**Kinds of sides.** Let $z$ be a pole side.

* *Mild:* $\theta\le b<1$ near $z$.
* *Regular:* $f$ is $C^1$ near $z$ and $0<a\le\theta\le b<\infty$ there. A regular side satisfies *(S)* if $\int\sqrt{|f'|}<\infty$ near $z$. This is the same as $\sum_i\sqrt{P(2^{-i-1}<t\le2^{-i})}<\infty$. It holds if $\log^p(1/t)$ is integrable for $P$ near $z$ with some $p>1$.
* *Analytic:* regular, $f$ real analytic near $z$, and $tf$ concave near $z$.

> **Theorem.** Let $f$ be a density on an interval $I$ that is a finite union of intervals on whose interiors $f$ is convex or concave. Let each infinite end of $I$ be light or regular, and each pole side mild or regular.
>
> (a) The conclusion of Theorem 1 of [UD] holds (normal limit plus Rayleigh terms, and the variances).
>
> (b) Let also each regular pole side satisfy (S) or be analytic. Let each regular infinite end satisfy (S), or be as in Proposition A of [count-gap-referee.md](count-gap-referee.md), or satisfy the hypotheses of [HT, Theorem B]. Then for fixed $n$ and in the Poisson model
> $$\frac{m^+-m^-}{\sqrt n}\Rightarrow\sum_{k=1}^K\sqrt{p_k}\,R_k ,$$
> jointly with $(m^--\mathbb Em^-)/\sqrt n\Rightarrow\sigma G$, with $G,R_1,\dots,R_K$ independent. First and second moments converge. If $f$ is constant on no interval, $\|m^+-m^-\|_2=o(\sqrt n)$. The corollary on visible bins of [CG] holds too.

"Analytic" without $\theta\to1$ rests on my finding 1. If you do not want to use it, add $\theta\to1$.

**What the poles add to the norm of the difference:** $C_fn^{1/2-(1-b)/12}\log^Cn$ for a mild side, $C_f(n^{1/3}+\omega^6)$ for an analytic one, $C_f\bigl(n^{1/3}+\omega^6+\sum_i\min(1,nP_i)\bigr)$ for one with (S).

**Tame densities.** Let $f$ be tame. Then every pole side has a limit $L\le1$ of $\theta$, and every infinite end is light or has a finite limit $-L$ of $xf'/f$ with $L\ge1$.

1. **Without [HT, Theorem B]** the gap theorem is proved for:
   * every density that is tame in the standard structure of [NL], bounded or not, such that each infinite end satisfies (S) or is as in Proposition A. (S) holds at an infinite end if $\mathbb E\log^p(1+|X|)<\infty$ for some $p>1$. So **all tame densities with bounded support are covered, with any poles**, and so are all with a moment of some positive order. Proposition A covers tails proportional to $1/(x\log^ax)$, $a>1$;
   * every density that is tame in any o-minimal structure, if (S) or analyticity holds at each critical pole ($L=1$), and (S) or Proposition A at each infinite end. Mild poles need nothing.
2. **With [HT, Theorem B]** it is proved for **every density that is tame in the standard structure**, with no condition on tails or poles. In another o-minimal structure it is enough that $f$ is analytic near each critical pole and each infinite end that fails (S).

For poles that fail (S), the standard structure enters through the two quoted facts on analyticity in [HT, section 4.6]. They are not needed if (S) holds at every critical pole and at every infinite end. The poles use neither Theorem B nor Lemma M of [HT].

**What stays open.** Critical poles that fail (S) and are not analytic. Regular poles without (S) for which $tf$ is not concave. Pole sides that are neither mild nor regular.

## 3. What I verified, and how

### 3.1 Section 2.1, mild sides

* $g=nt^3k^2/f=\theta^2\lambda\le\lambda\to0$. By convexity $k(t)\ge\frac{f(t)-f(t_0)}{t_0}\ge\frac{f(t)}{2t_0}$ for small $t$. At $t=n^{-1/3}\omega^{10}$ this gives $g\ge\omega^{30}\frac{f(t)}{4t_0^2}\ge\omega^{30}$. So $w_1\le n^{-1/3}\omega^{10}$. $k$ may jump, and then $w\in[w_1,2w_1)$ is the right choice.
* Hypotheses of Lemma 1 on $Q=[\frac w2,w]$: $wm_0=\lambda(w)\ge g(w)$, and $n^2k(w)^2w^3/m_0=g(w)$. $|f'|\ge k(w)$ on $Q$, as $k$ is nonincreasing in $t$.
* $N^{3/2}=nf^2/k=\lambda/\theta\ge\lambda$, and $\lambda$ increases. So $N\ge\omega^{20}$ on $[w,t_0]$.
* *Top piece.* $\frac s2<w_1$ holds for every shell, also the first, because $w<2w_1$. So $g(\frac s2)<\omega^{30}$, and $n|J|^3k(\frac s2)^2\le16c^3f(s)$ for $|J|\le cs\omega^{-10}$. The sum over shells is geometric with ratio $2^{-(1-b)/2}$. $\lambda(w)\le Cnw^{1-b}$ gives $n^{1/2-(1-b)/6}\omega^C$.
* The constant may explode as $b\to1$. But $b<1$ is fixed.

### 3.2 Section 2.2, regular sides

* *Case 1, $\lambda(q)\le\frac Y{32}$.* I went through [UD, Lemma 4] with this in place of $\theta\to1$. $x_+\ge2q$. $m_2=\frac Yq\ge nf(q)$ since $f$ decreases, so $m_2/n\to\infty$. $m_3\le\frac{m_2}{32}+\frac{2n}{r_0}\le\frac{m_2}8$. The savings and the noises use only $m_3\le\frac18m_2$, $|E_3|\ge q$ and $Y=\omega^6$.
* *Case 2, $\lambda(q)>\frac Y{32}$.* Here $w=2\eta q$, $1-\eta=2^{-1/b}$. Then $wm_0=2\eta\lambda(q)$ and $n^2k^2w^3/m_0\ge8\eta^3a^2\lambda(q)$. Both are at least $c(a,b)\,\omega^6$. $Q\subset[0,x_+]$, so the bin contains $Q$.
* The two cases cover every $n$. They may alternate as $n$ grows, and this does no harm.
* *$\theta>1$ on some scales.* Then $\lambda$ increases towards the pole on these scales. Case 1 or 2 is decided at the one point $q$. The rest is [T], whose condition (R) allows any $a\le\theta\le b$. I checked (2.1) to (2.4) there, the monotonicity of $\ell$ ($\frac{d\ln\ell}{d\ln x}=\frac{2+\theta}3>0$), and $y\ge1$ for all blocks. None of them needs a monotone $\lambda$.
* The one-sided problems for fixed $n$ use the same cuts, all inside the bin.

### 3.3 Section 5.2

* The bound $h_1(n)$ holds for all samples at once: $\frac1{2n^2h}\le\frac{2n}{h_0}$. The least loss is at most $0$, for a bounded interval because one bin gives $-\frac1{|I|}$.
* Knots at or near $z$ are not moved, since $\varphi$ is the identity there. An observation has a positive distance to $Z$ almost surely. Unbounded bins cost $0$ before and after. The samples with distinct observations off $Z$ form an open set of full measure, and the order statistics have a density. So Rademacher's theorem applies.
* The derivative argument moves one observation in $O$. It needs $f$ continuous there and nothing at the pole.
* The proof gives equal forces for all minimizers with a knot at $x_i$, also zero forces. So (A1) follows for unbounded $f$.

### 3.4 Section 5.3

* On $[s,2s]$, $s=n^{-1/6}$: $g\ge cnt^3\ge cn^{1/2}$ and $\ell=tg^{-1/3}\le Csn^{-1/6}$. So there are at least $cn^{1/6}$ cells.
* $k(s)\le f(s)/s$ and $k(2s)\ge f(2s)/(2t_0)$. So $k(s)/k(2s)\le C/s$. Each step but the last ends at a point where $k$ has doubled. So there are at most $C\log n$ steps in the shell, and more than $u_0+1$ tame blocks. $w\le2n^{-1/3}\omega^{10}<s$. So the last $u_0+1$ tame blocks before $w$ lie in $\{t\le2s\}$.
* $y(0,2s)\le\frac{\lambda(2s)}{1-b}\le Cns^{1-b}=Cn^{1-(1-b)/6}$, and $N\le CnP(I)$. So the norm is $n^{1/2-(1-b)/12}\log^Cn$. A run after a block has $N\le2N$ of this block.
* $\theta\to0$ is the easy case, as $b$ can be taken small. For $b$ close to $1$ the gain is small but positive.
* The top piece and the last blocks are bounded by envelopes. These hold for all minimizers at once and depend on data in $\{t\le2s\}$. So the difference of two minimizers there is $o(\sqrt n)$ in $L^2$, and conditioning on $N=n$ costs a constant factor.

### 3.5 Section 5.4

$|f'|\asymp f/t$ gives $\int_{\rm shell}\sqrt{|f'|}\asymp\sqrt{P_i}$. The sum over shells is that of [CG, (4.1)], with finding 3 for both ends of the row. $f$ is convex near $z$, so [CG, Lemma 3] applies to A-blocks. For fixed $n$ no bin that meets the row reaches $\kappa_-$, unless it contains $K$. So guards inside $(0,\kappa_-)$ suffice.

### 3.6 Section 5.5

* **(4.1) and (4.2) of [HT].** Rederived from $aE_l-bE_r=-e+2\gamma\bar g$ and from $\partial_aE_l=\frac{2H}h(A-h|f'(a)|+f(a)-f(b))$. They hold for every $C^1$ function $f$.
* **Signs.** $\psi$ concave means $g=-\psi'$ nondecreasing. So $\Gamma_1=g(a)-\bar g\le0$ and $\Gamma_2=\bar g-g(b)\le0$. With $\delta_0=0$ and $J_0=a>0$, (4.2) gives $\delta_j>0$ and (4.1) gives $J_j\ge J_{j-1}$. Then $x_j\dot E_j=J_j+2E_j\delta_j>0$ for $E_j>0$. The proof needs only $f$ convex and $\psi$ concave. The energy of the last bin is not needed.
* **Domain.** Along a ray upwards knots move to the left. So a chain never reaches $R$, and $E_1,\dots,E_{r-1}$ stay positive. $E_{j+1}\le E_j$, so $H_j\le\sqrt E$ and bins keep a positive length. The common domain is open and consists of rays, and its section over each $a\in(0,R)$ is not empty. The path argument is applied to the intersection of the two domains, which is what is needed.
* **Different counts.** $\psi(s)\to0$ since $f$ is integrable. The lower bound for the noise sum is Cauchy and Schwarz, and the upper bound uses knots at distance $O(y)$ from $t_i$. The first term is the same for both chains, so only $K$ remains. $\partial_lL$ is the left energy because the chain is critical. $0\le K_{\mathbf c}(l_2,r)\le(r-l_2)/l_2^2$. So $\Delta K\equiv0$. At $\tau=-p_i$ the coefficient of $\ln^2$ is positive and the mixed terms are linear in $\ln$. So the sets $\{p_i\}$ agree. For equal sums this gives $\mathbf c=\mathbf c'$, also for permutations and if one chain is a single bin.
* **Null set.** The image of a null set under a $C^1$ map of the plane is a null set. Only $\mathbf c$, $\mathbf c'$ and the indices of $a,b$ enter, finitely many for each $n$. The map uses no other property of the sample.
* **Common knots at one place with different counts** are stationary for both, by Lemma 1. They stay inside a chain.
* **Which part of the row is covered.** The part from the first to the last but one forced knot. All bins there start at some $a>0$ and end before $\kappa_-<R$. Heights do not increase to the right, and the observation at the last but one forced knot lies in a bin of positive height. So all these bins are occupied. Bins that begin at the left of the pole, at the pole or in the core lie before the first forced knot. They are counted with their first observation, in the core or in a block before or at the first decoupling one. Empty bins do not matter there.
* **The other side of the pole** enters only through "no bin contains $[0,x_+]$". It may be anything.

### 3.7 Tame densities

$\frac12tf(t)\le P(\frac t2,t)$ gives $\psi(0+)=0$. If $\psi''\ge0$ near $0$, then $\psi(t)\le\frac t{t_1}\psi(t_1)$ and $f$ is bounded. So $\psi''<0$ near a pole. $L>1$ is impossible, $L<1$ is mild, $L=1$ is regular with $a=\frac12$, $b=2$. At an infinite end $L=\infty$ and $1<L<\infty$ satisfy "light" or (S). $L=1$ without (S) satisfies the hypotheses of Theorem B, by [HT, section 4.6]. So no case is left out.

### 3.8 Flat intervals next to poles

I went through [V, Lemma 10] with $E_1=[l,\alpha)$ containing a pole at $\alpha$. $|E_1|\,|H_0-\bar f_{E_1}|\le n^{-1}\sqrt{|E_1|G}=o_P(n^{-1/2})$, and the exchange uses $|E_1|(H_1+H_0-2\bar f_{E_1})$ only. This is right for $f\in L^1$.

### 3.9 Numerical checks

Scratch programs, not kept in the project.

* **Lemma M\* and the identities.** 239 chains with 481 bins, 50 digits, $f=1/(x\log^A(1/x))$, and the same plus $c_1x^{-p}+c_2x^{-q}$ with $p,q<0.95$. Right ends up to $10^{-1.5}$, $\psi(a)/\gamma$ between $10^{-3}$ and $10^4$. No sign was violated. The recursion agreed with difference quotients of the exact shooting, largest relative error $3\cdot10^{-30}$.
* **The table in section 5.5.** From $L=\frac{S^2}{r-l}-y^2K$ the difference of the right ends is $-\frac{(r-l)^3}{2S^2}\,\partial_l\Delta K$ times $sy^2$. This gives $0.035258,\,0.023894,\,0.040132$. Direct shooting at $s=10^{-10000}$ gives $0.035254,\,0.023891,\,0.040127$. All twelve numbers of the table are confirmed.
* **Section 2.2.** $10^6$ random configurations of Lemma 4 for each of $\omega=10^2,10^3,10^4$, with $m_3\le\frac{m_2}8$ and (2.1) of [UD] with constant $1$. The gain was at least $0.15\,YM$. For three oscillating $\theta$ with values between $0.25$ and $1.58$, $m_3\le0.026\,m_2$ whenever $\lambda(q)\le\frac Y{32}$, and both cases occur.
* **Sections 2.1 and 5.3.** For $\theta=0.3+0.29\sin(4\ln(\ln\frac1t+20))$, $\log(1/t)$ and a slower pole, $\log n$ from $400$ to $1500$: the bound for $w_1$, $N\ge\omega^{20}$, at least $n^{0.27}$ cells on the shell, at most two doublings of $k$. For smaller $n$ the powers of $\log n$ dominate, so this says nothing about practical $n$.
* **Section 5.2.** $f=4/(x\log^2(1/x))$ on $(0,e^{-4})$, $n\le5$, observations above $10^{-3}$, a heuristic optimizer with refined free knots. In 2051 samples the numerical derivative of the least loss in one observation agreed with the force up to $10^{-3}$ (relative), except in two samples with an error below $10^{-2}$. In one sample the heights were not monotone, and at least one free knot was not stationary. I take these to be failures of the optimizer, but I did not trace them. This is a weak test.

## 4. What I could not check

* [HT, Theorem B] and its Lemma M, and the report on it. Taken as given.
* The proofs of the two quoted facts on analyticity. Without them a critical tame pole that fails (S) is covered only if one sees directly that $f$ is analytic near it.
* The lemmas of [T], [V], [A], [H1] and [NL]. I read [T, sections 2 to 6], [A, sections 2 to 7 and 14], [V] and [NL, section 3] to see that they are used as stated. I did not rederive their constants.
* Section 3 of the report. It was not part of my task, except section 3.5.
* My finding 1. **It needs a second reader if the weaker hypothesis is used.**

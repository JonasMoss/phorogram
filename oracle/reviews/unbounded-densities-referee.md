# Referee report: unbounded-densities.md (the number of bins for tame densities with poles)

By an AI agent. Sections 2 and 5 were [refereed](unbounded-gap-referee.md) later: correct, with minor repairs there.

**Verdict: correct.** Theorem 2 of [unbounded-densities.md](../notes/unbounded-densities.md) is proved, given the quoted notes, and it implies Theorem 1. I found no gap in the reuse of [A] and [T]. The findings are one wrong citation and a few places that the lists in the note leave out. None of them changes a proof.

**More is true.** Two short arguments remove most of the first open point in section 10 of the note (section 2 below). The gap theorem also extends to poles, and section 5 has a complete proof for it.

| Question | Answer |
|---|---|
| Proposition 3: is $\sup f<\infty$ replaced everywhere in [A]? | Yes. My own list is in section 3.1 |
| Proposition 5: is $P(X<z)=0$ used only for bins that cross $z$? | Yes |
| Fixed $n$, one-sided problems, constants free of $\Theta$ | Correct |
| Flat interval next to a pole, [V, Lemma 10] | Holds for $f\in L^1$ |
| Lemmas 1, 2 and 4 | Rederived, correct |
| Theorem 2 implies Theorem 1 | Yes |
| Gap theorem for unbounded densities | Proved here for tame densities in the standard structure. At infinite ends without (S) it needs Theorem B of [count-gap-heavy-tails.md](count-gap-heavy-tails.md), which is still being refereed |

[NL], [A], [T], [V], [H1] are as in the note. $y=nP$, $\omega=\log n$, $\lambda(t)=ntf(t)$, $\theta=t|f'|/f$, $t$ is the distance to the pole.

## 1. Findings

### 1. The citation for $1/(|x|\log^a(1/|x|))$ with $a>2$ is not enough. Minor

*Place.* Table in section 1, row 5, and section 9. The same sentence is in [NL, section 4].

*Problem.* [V, Lemma 2] asks for $\sum_j\sqrt{P(E_j)}\,(1+j+\Lambda_j)<\infty$. Here $P(E_j)\asymp j^{-a}$ and $\Lambda_j\asymp j$. So the sum is of order $\sum j^{1-a/2}$, which is finite only for $a>4$.

*Repair.* The statement is true for $a>2$. Check (C) directly, as [V, section 1] does for the tail. On a shell $|f'|\asymp f/t$ and $|S|\asymp t$. So $q\asymp p\asymp j^{-a}$, and $\sum_jj^{-a/2}\sqrt{\log j}<\infty$ for $a>2$. Cite this computation in place of Lemma 2.

### 2. The table in section 5 is not complete. Minor, all missing places are harmless

*Place.* Proof of Proposition 3, "every place where $F$ is used".

*Missing.* These places also use a bounded $f$, or a constant $C_f$ that comes from it.

* [A, section 14], unbounded bins at the top: "$nP(J)\ge c_fn^{1/3}\log^2n$ for $J=[\beta-w_n,\beta]$". Now use $y(Q)\ge\omega^2/2$, as Lemma 1 of the note does.
* [A, section 7], the cut at $x_0$: "$f$ and $k$ are bounded above and below, so cells have length at most $C_fn^{-1/3}$". This is local at $x_0$.
* [A, section 2]: the cost of a bin is written with $\int(\varphi-\bar\varphi)^2$. This is infinite if the bin holds a pole with $f\notin L^2$. Lemma 2 of [A] uses only the change of the cost under a cut. It needs the means of $f$ only.
* [A, section 6], bottom: $N(y_0)\le nF\lambda_0$. This is $f$ near $\alpha$. It is covered by the row "bottom", but not named.

*Repair.* Add the four lines.

### 3. The list of uses of $P(X<z)=0$ in [T] can be completed. Minor

*Place.* Proof of Proposition 5.

*Missing.* [T, section 2] and the paragraph on moments use that the end piece $(0,x_*)$ has $y\le G_0$. The core has $y=2\omega^6$. This does no harm, because the core is not in $\mathcal T$, and in the Efron and Stein sum the size of an outer piece does not occur. The second right guard of [T, section 3], $|W|\le\frac14(\lambda+y)$, is there only for bins with $l<0$. It may stay.

### 4. The open point in section 10 is too pessimistic. Improvement

*Place.* Section 10, first item. See section 2.

## 2. A stronger Theorem 2

> **Theorem 2\*.** In Theorem 2 of the note the two kinds of pole sides may be replaced by these.
>
> * *mild:* $\theta\le b<1$ near $z$,
> * *regular:* $f$ is $C^1$ near $z$, and $a\le\theta\le b$ there, with any constants $0<a\le b<\infty$.

So $\theta$ may oscillate between $0$ and $\frac12$, and also between $\frac12$ and $1$. Both cases are listed as open in the note. What stays open is $\liminf\theta=0$ together with $\limsup\theta\ge1$.

### 2.1 Mild sides: one choice of $w$

Let $k=|f'|$, which is nonincreasing in $t$, and
$$
g(t)=\frac{n\,t^3k(t)^2}{f(t)}=\theta^2\lambda .
$$
Let $w_1=\inf\{t\le t_0:g(t)\ge\omega^{30}\}$. It is positive, as $g\le\lambda\to0$ for $t\to0$. Choose $w\in[w_1,2w_1)$ with $g(w)\ge\omega^{30}$. I check the three items of Lemma 2.

0. *$w$ is small.* By convexity $k(t)\ge\frac{f(t)}{2t_0}$ for small $t$. So $g(t)\ge\frac{nt^3f(t)}{4t_0^2}$, and $w_1\le n^{-1/3}\omega^{10}$ for large $n$.
1. *No bin contains $Q=[\frac w2,w]$.* Put $m_0=nf(w)$. Then $wm_0=\lambda(w)\ge g(w)\ge\omega^{30}$, which is (i). And $n^2k(w)^2w^3/m_0=g(w)\ge\omega^{30}$, which is (ii). $f$ varies by at most the factor $2^b\le2$ on $Q$.
2. *$N(t)\ge\omega^{20}$ for $w\le t\le t_0$.* $N^{3/2}=\lambda/\theta\ge\lambda(t)\ge\lambda(w)\ge\omega^{30}$, because $\lambda$ increases.
3. *The top piece.* Take a shell $\{\frac s2\le t\le s\}$ with $s=2^{-j}w$. Its lower end is below $w_1$. So $k\le k(\frac s2)$ on the shell, and $g(\frac s2)<\omega^{30}$. An interval $J$ in the shell with $|J|\le cs\,\omega^{-10}$ is fine, since $n|J|^3k(\frac s2)^2\le f(s)$. So the shell consists of at most $C\omega^{10}$ fine intervals, each with $y(J)\le C\lambda(s)\omega^{-10}$. Its count has $L^3$ norm at most $C\omega^5\sqrt{\lambda(s)}$ while $\lambda(s)\ge1$. $\lambda$ falls geometrically. The sum is at most $C\omega^5\sqrt{\lambda(w)}+C\omega^{10}$. (Shells with $\lambda(s)<1$ have together $y\le C$, and one counts observations.) As $\theta\le b$, $f(t)\le Ct^{-b}$, and
$$
\lambda(w)\le Cnw^{1-b}\le n^{1-(1-b)/3}\,\omega^{C}.
$$
So the norm is at most $n^{1/2-(1-b)/6}\omega^C=o(\sqrt n)$. $\square$

This also merges the two cases $\theta\to0$ and $a\le\theta\le b<1$ of the note.

### 2.2 Regular sides: no bin crosses

Section 6 of the note uses $\theta\to1$ only for (6.1), that is for $q\,nf(q)\le\frac Y{32}$ at the point $q$ with $y(0,q)=Y=\omega^6$. Without $\theta\to1$ there are two cases for this $q$.

* *$q\,nf(q)\le\frac Y{32}$.* Then the proof of Lemma 4 holds as it stands. $y(q,2q)\le q\,nf(q)<Y$ gives $x_+\ge2q$. The part of $E_3$ up to $r_0$ adds at most $nf(q)\le\frac{m_2}{32}$ to $m_3$. $f$ is decreasing, so $\frac{m_2}n\ge f(q)\to\infty$. So $m_3\le\frac18m_2$, and nothing else is used.
* *$q\,nf(q)>\frac Y{32}$.* Then $\lambda(q)\ge\omega^6/32$. Take $Q=[(1-\eta)q,q]$, with $\eta=\eta(b)$ so small that $f$ varies by at most a factor 2 on $Q$. On $Q$ $|f'|\ge\frac{af(q)}q$. So in Lemma 1 $wm_0\ge c\lambda(q)$ and $n^2k^2w^3/m_0\ge c\,a^2\lambda(q)$, with $c=c(b)$. Both are larger than $\omega^2$ for large $n$. So no bin contains $Q\subset[0,x_+]$.

In both cases no bin contains $[0,x_+]$. The rest is [T] with the constants $a,b$, which is how [T] is written. $C$ in Proposition 5 then depends on $a,b$, and not on $\Theta$. $\square$

## 3. What I verified in the main proof

### 3.1 Proposition 3, my list for [A]

I read sections 2 to 7 and 14 of [A] and wrote this list before I compared it with the table.

| Place in [A] | What is used | With poles |
|---|---|---|
| Section 2, $\ell,N,\varphi,V$ | local, and $P(J)$ | Fine. $V(J)$ is finite for every $J$ |
| (2.1) | $f\le F$ on $U$ | Used only for "Few observations" in case (a), with $\sup_Uf$ |
| Lemma 1 | noise of new parts at most $Cn F\log n$ | Lemma 1 of the note |
| Lemma F | slopes in $[1,2A]$ inside one tame block | Local |
| Lemma 2 | a mean over $[l,p]$, a change of cost, $V(l,p)\le CH_1\lvert g\rvert$ | Needs $f\in L^1$ only. If $\lvert M_1\rvert$ is huge, so is $\lvert g\rvert$, and $\lvert g\rvert\ge1$ always |
| Lemma 2, right side | $r\le\beta$ | $r\le\beta-\frac w2$ now, since a bin that starts at or left of $\beta-w$ and ends later contains $Q$ |
| Lemma 4, left guard | exponential inequality in the time $V$. For $f$ increasing, $f\ge f_j(1-At/\sqrt{N_j})$ on the left | No upper bound on $f$. The jumps are $N_j^{-1/2}$ wherever the data lie |
| Lemma 4, right guard, (i) and (ii) | $V\le\lvert J\rvert+\int\varphi$, $k$ monotone | For $f$ increasing $f_i\ge f_j$, and the first alternative of (ii) applies. An infinite $\varphi(\beta-)$ does no harm |
| Lemma 4, error $n^{-30}$ | $N_j\ge\Lambda_n$ | Lemma 2, item 2 |
| Section 6, top | $q\le Fw_n$, $V\le F$ | Case (a) with $\sup_Uf$, case (b) with Lemma 2, item 3 |
| Section 6, bottom | $f$ and $k$ near $\alpha$ | A pole is never a bottom, as $\lvert f'\rvert\to\infty$ there |
| Section 6, few observations | $k\le F/w_n$, three cases for $f(\alpha)$ | Case (b) needs $f(\alpha)>0$. The note cuts $U$ for this. The cut makes a new top with $f>0$ and $k>0$, which is case (a) |
| Greedy cells | $k$ bounded on $[c,c']$. $N$ falls by a factor $0.75$ in a run of steps | $k(\beta-w)<\infty$. The factor uses only that $f$ changes little on a step, which follows from $N\ge\Lambda_n$. The number of doublings of $k$ is not used |
| Windows | compact $G\subset\bigcup U^\circ$, exceptional pieces shrink | $w\to0$ in all cases. [H1, section 4] is for every density |
| Lemma 5 | exceptional pieces have $L^3$ norm $o(\sqrt n)$, at most $Cn$ pieces, $m\le N$ | True. A gap across a pole holds at most two top pieces |
| Cut at $x_0$ | $f,k$ near $x_0$ | Local |
| Section 14 | $f\le F$ and $k\le F/w_n$ on the infinite $U$, unbounded bins | $\sup_Uf$. The bound $C_0\omega$ is for every density |

*The special questions.*

* **$w$ against $n^{-1/3}\omega$.** For $a\le\theta\le b$ $w$ can be a power of $n$ smaller than $n^{-1/3}$. This is allowed. What matters is that $Q$ is long in the units at $w$. This is condition (ii): it says $\bigl(\frac w{\ell(w)}\bigr)^3=\theta^2\lambda(w)\ge\omega^2$.
* **$\theta\to0$, $w=n^{-1/3}\omega^{10}$.** The count of the top piece has norm $\lambda(w)^{2/3}\le n^{4/9+\epsilon}$. I rederived it.
* **Order of the limits.** $\Theta$ is fixed while $n\to\infty$. So $\sup_Uf$ next to a critical pole may depend on $\Theta$. It enters only $o(n)$.
* **Bins from the left into $U$.** If a zero, a gap in the support, or a heavy pole lies beyond the bottom of $U$, the left guard and Lemma 2 allow it.

### 3.2 Lemmas 1, 2 and 4

I rederived all three, with the identity (2.2). The constants $\frac1{1024}$, $\frac{wH_0^2}{16}$, $\frac{YM}{64}$ and the three cases are right.

* *Observations at knots and $m^\pm$.* (2.1) holds for open and closed intervals. The lemmas exclude a bin from every limiting minimizer. So they hold for $m^+$ and $m^-$ alike.
* *Existence.* An occupied bin with $c$ observations costs $\frac cn\cdot\frac1h(\frac cn-2P(B))$, and $P(B)\to0$ uniformly as $h\to0$. So the lengths of occupied bins are bounded below, also if $f\notin L^2$.
* *Pole at an end of the support.* Then $y_1=0$ in Lemma 4, and the noise of $E_1$ is $0$. If the bins partition the support, $l\ge0$ always.
* *Two poles of different kinds at $z$.* The mild side excludes bins that contain its $Q$, the critical side excludes bins that contain $[0,x_+]$. A short bin across $z$ is counted in the top piece of one side or in the core.
* *A zero of $f$ on the other side.* If $f$ is convex there, $z$ is a bottom of that $U$, with its set $T'$. If $f$ is concave, $z$ is a top, case (a) with $f(\beta-)=0$. I checked (i) and (ii) for it.

*Numbers.* $5\cdot10^6$ random configurations each, with $C_1=1$ and free $H_0$. Lemma 4: the gain was at least $0.098\,YM$ for $\omega=30,100,1000$. Lemma 1: always a gain for $\omega=10^4$ and $10^5$, and not always for $\omega=100$. This agrees with section 8 of the note.

### 3.3 Proposition 5

I read [T, sections 2 to 6] and looked for every use of the left side of the pole.

* *Guards.* They are asked for $0\le l<x$ only. The left guard may run through the core down to $0$. Its bounds need only $y\ge k$ over $k$ blocks and $y(\frac x2,x)\ge c\lambda(x)$.
* *[T, Lemma 2].* For $0\le l<\frac x2$ (2.3) holds, also for $l$ in the core, since $f$ decreases on $(0,r_0]$. Only the paragraph "Pole, $l<0$" uses $P(X<z)=0$.
* *[T, Lemma 4].* Step 1 needs $\tau-l\le\tau$, that is $l\ge0$. Step 2 needs $l_0\ge0$. If $l_0<0$, then $[l_0,k)$ contains $[0,x_+]$, because $k>x_1\ge x_+$. An empty bin $[l_0,k)$ is excluded as well, since Lemma 4 of the note does not ask that the bin is occupied.
* *Block sizes near $x_+$.* The first block is a B-block or an A-block, by the value of $\lambda(x_+)$. All facts on blocks are about intervals to the right of $x_+$. The start $x_*$ plays no role in them.
* *Constants.* [T] asks for $0<a\le\frac12$, $b\ge1$. So $a=\frac12$, $b=2$ is allowed.
* *Bins from the core or from just left of the pole.* Bins with $0\le l<x_+$ are treated by [T]. Bins with $l<0$ do not reach $x_+$, off an event of probability $Cn^{-9}$ for each of the two data sets.
* *Efron and Stein.* If no block between the resampled piece and the start of the row decouples, the change may run through the core. Counts there are not in $Y_{\mathcal T}$.

### 3.4 Fixed $n$

* The one-sided problem holds the pole and everything beyond it. Lemma 4 has the forced knot $x_0^{(i)}$ as an end, and its proof only needs $r\ge x_+$. The proof of Proposition 5 is the same.
* The one-sided problem uses data of probability at most $1-c_i$, and $c_i$ depends on $K_i$ only. So $C$ in (7.2) is free of $\Theta$.
* The exceptional events cost $n^2\cdot\sqrt n\,\bigl(e^{-c_\Theta n^{1/6}}+n^{-9}\bigr)=o(1)$ in second moments.
* The core has a binomial number of observations with mean $2\omega^6$. So its norm is $O(\omega^6)$ given $N=n$.
* The two sides of a two-sided critical pole are treated one after the other. Only $(s+t)^2\le2s^2+2t^2$ is needed.

### 3.5 Flat intervals next to a pole

I went through [V, Lemma 10] with a pole whose tip is an end $\alpha$ of $S$.

* *Knots near $\alpha$.* $f$ is not constant near $\alpha$. Averages over fixed intervals suffice, and all parts have length bounded below.
* *Case 2.* $\sqrt{|E_1|G}\le|W(E_1)|+O_P(\sqrt{n|E_1|})$, and $W(E_1)=o_P(\sqrt n)$ because $P(E_1)\to0$ as $l\to\alpha$. This gives $|E_1||H_0-\bar f_{E_1}|=o_P(n^{-1/2})$ and $|E_1||H_0-a|=o_P(n^{-1/2})$, and so $e_1$. In the exchange only $|E_1|(H_1+H_0-2\bar f_{E_1})$ occurs. It is $o_P(n^{-1/2})$, also if $\bar f_{E_1}\to\infty$.
* *Case 3.* $\alpha$ and $\beta$ are inserted one at a time. Nothing about $f$ is used.
* *$W/\sqrt n$* has a continuous limit for every density. The envelopes and $m^-_S\le3$ are local.

So the example $f=1$ on $(-\frac12,0)$ with a pole to the right of $0$ is covered.

### 3.6 Theorem 2 implies Theorem 1

Near a point where $f$ is unbounded, $f$ is monotone and tends to infinity. $\theta$ is definable and has a limit $L$. If $L>1$, integration of $(\log f)'=-\theta/t$ gives $f\ge ct^{-1-\epsilon}$. $L<1$ is mild and $L=1$ is critical, with $f\in C^1$ near $z$. At an infinite end $f\to0$. A convex or concave function is bounded on compact parts of the interior, so poles lie at ends of pieces. The rest is [NL].

### 3.7 The assembly

(7.1) and (7.2) and the order $n\to\infty$, then $L\to\infty$ and $G\uparrow$, then $\Theta\to\infty$ are right. The windows lie in the sets $U$, and the flat parts depend on other data. So the independence in the limit is that of [NL].

## 4. Attempts to break it

* *A bin from the mild side that ends exactly in the critical core.* It has its first observation in the top piece, and is counted there. The envelope of [H1, (5)] is a function of the data in the interval and bounds the count for all minimizers.
* *Many core observations against few blocks.* For $1/(t\log^2(1/t))$ there are about $\sqrt n$ B-blocks between $x_+$ and $\lambda=\kappa_0$. The core adds $2\omega^6$ expected observations. This is $o(\sqrt n)$.
* *$H_0$ close to $m_1$ with a far left end.* Then $m_1>\omega^2M\ge\omega^2H_0$ is impossible, and the noise is at most $C\omega^3M$.
* *$\theta>1$ at some scales next to a critical pole.* (6.1) uses $|1-\theta|$, and $y(0,q)$ is still finite. No problem.

## 5. The gap theorem for unbounded densities

[count-gap.md](../notes/count-gap.md) = [CG] and [count-gap-heavy-tails.md](count-gap-heavy-tails.md) = [HT].

### 5.1 Where [CG] uses that $f$ is bounded

| Place | Use | Now |
|---|---|---|
| Lemma 1, "$V$ is locally Lipschitz" | $P(B)\le h\sup f$, twice | Section 5.2 |
| Lemmas 2 and 3 | none. $f$ is continuous on $J$ | Unchanged |
| Section 4.1, "At the top" | $\ell\le C_fn^{-1/3}$, $N\le C_fn^{2/3}$ up to the top | Mild poles: section 5.3. Other tops: $\sup_Uf$ |
| Section 4.1, "Next to $T'$" | $k\le\sup f/w_n$ | $\sup_Uf$. $T'$ is empty for a $U$ with a pole |
| Section 4.1, exceptional pieces, event $\Omega$ | [A] | Proposition 3 of the note |
| Section 4.2 | regular ends at infinity only | Critical poles: sections 5.4 and 5.5 |
| Section 4.3, flat intervals | [NL], [V] | Section 3.5 above |

> **Theorem G.** Let $f$ be as in Theorem 2\*. Suppose that each regular pole side and each regular infinite end is of one of these kinds:
>
> * (S): $\int\sqrt{|f'|}<\infty$ near it,
> * *analytic pole side:* near $z$ $f$ is real analytic, $\psi=tf$ is concave, and $\theta\to1$,
> * *analytic infinite end:* the hypotheses of [HT, Theorem B].
>
> Then Theorem 1 and the corollary on visible bins of [CG] hold for $f$, for fixed $n$ and in the Poisson model.

**Tame densities.** Let $L=1$ at a pole side. $\psi=tf$ is definable, positive and tends to $0$. So it increases near $z$, and $\psi''$ has one sign. If $\psi$ were convex, then $\psi\le Ct$ and $f$ would be bounded. So $\psi$ is concave. In the standard structure definable functions of one variable are analytic off finitely many points, by the two facts quoted in [HT, section 4.6]. **So the gap theorem holds for all tame densities of the standard structure, bounded or not.** For infinite ends without (S) this rests on [HT, Theorem B]. The poles do not need that theorem, nor its Lemma M. If (S) holds at all infinite ends, only the two quoted facts on analyticity are needed, and not even these if (S) also holds at the critical poles.

### 5.2 [CG, Lemma 1] for unbounded $f$

> Let $f$ be a density that is locally bounded off a finite set $Z$, and continuous on an open set $O$. Then the conclusion of [CG, Lemma 1] holds.

*Proof.* Fix $n$. Almost surely no observation lies in $Z$. Let $x$ be such a sample, and take the neighbourhood of $x$, outside which the map $\varphi$ is the identity, away from $Z$. $f$ is bounded on it.

*Lengths.* An occupied bin contributes $\frac c{nh}\bigl(\frac cn-2P(B)\bigr)$. Let $h_0=h_0(n)$ be such that $P(B)\le\frac1{4n}$ for all $h\le h_0$. For $h\le h_0$ the contribution is at least $\frac1{2n^2h}$. For $h>h_0$ it is at least $-\frac2{h_0}$. There are at most $n$ occupied bins, and the least loss is at most $0$. So occupied bins of minimizers have length at least some $h_1(n)>0$.

*Lipschitz.* Moving the knots by $\varphi$ changes each $h$ and each $P(B)$ by $O(|x-x'|)$, because knots move only where $f$ is bounded. As $h\ge h_1$, the loss changes by $O(|x-x'|)$. So $V$ is locally Lipschitz on an open set of samples of full measure. The rest of the proof there is unchanged. It uses $f$ at the knot $x_i\in O$ only. $\square$

(2.3) and the exchange (A1) of [count-gap-referee.md](count-gap-referee.md) follow as before.

### 5.3 Mild poles

Let $w$ be as in section 2.1. By Proposition 3 the blocks and the event $\Omega$ are as in [CG, section 4.1]. On $\{w\le t\le t_0\}$ $N\ge\Lambda_n$. So $f$ varies over $u_0+1$ blocks by a factor $1+O(1/\log n)$, and [CG, Lemma 3] applies between forced knots. The top piece has a count of norm $o(\sqrt n)$. It remains to bound the last $u_0+1$ tame blocks before $t=w$, with their runs of steps.

**These blocks lie in $\{t\le2n^{-1/6}\}$.** Let $s=n^{-1/6}$, which is larger than $w$. On the shell $[s,2s]$ $g(t)\ge cnt^3\ge cn^{1/2}$. So $\ell(t)=t\,g(t)^{-1/3}\le Csn^{-1/6}$, and the shell meets at least $cn^{1/6}$ cells. As $k(s)\le\frac{f(s)}s$ and $k(2s)\ge\frac{f(2s)}{2t_0}$, $k$ doubles at most $C\log n$ times on it. So at least $cn^{1/6}-C\log n>u_0+1$ cells are tame blocks.

By (4.1) of the note $y(0,2s)\le Cns^{1-b}$. A tame block has $N\le CnP(I)$. So $N\le Cn^{1-(1-b)/6}$ for these blocks, and their counts have together norm at most $n^{1/2-(1-b)/12}\log^Cn=o(\sqrt n)$. For fixed $n$ conditioning costs a constant factor, since the counts concern a set of small probability. $\square$

### 5.4 Regular poles with (S)

[CG, section 4.2] holds with these changes. The row is that of section 6 of the note, from $x_+$ to $K$. Lemma 4 of the note, or section 2.2 above, excludes bins that cross the pole, off an event of probability $Cn^{-9}$. $f$ is convex near $z$. With $P_i=P(2^{-i-1}<t\le2^{-i})$, (S) is the same as $\sum\sqrt{P_i}<\infty$. The core adds at most $C\omega^6$. So the norm is at most
$$
C_f\Bigl(1+\omega^6+n^{1/3}+\sum_i\min(1,nP_i)\Bigr)=o(\sqrt n).
$$
For fixed $n$ ask for the guards inside $(0,\kappa_-)$ only, with $\kappa_-$ the end of $K$ that is far from the pole. $\square$

### 5.5 Analytic poles, without (S)

This is the case $1/(t\log^a(1/t))$ with $1<a\le2$. I follow [HT, section 4]. **At a pole its long Lemma M becomes a few lines, because two signs change.**

*Set-up.* Let $z=0$, on the right. On $(0,R)$ let $f$ be analytic, convex and decreasing, and let $\psi=xf$ be increasing and concave. For a bin $[a,b)$ with weight $\gamma=\frac cn>0$ and length $h$ let $H=\frac\gamma h$ and
$$
E_l=H^2-2H\bar f+2Hf(a),\quad E_r=H^2-2H\bar f+2Hf(b),\quad A=H-2\bar f+f(a)+f(b).
$$
$A\ge H>0$, since $f$ is convex. Fix $a$ and $\gamma$. Then $\partial_bE_l=-\frac{2H}hA<0$, and $E_l\to\infty$ as $b\downarrow a$. So $E_l=E$ has at most one solution $b\in(a,R)$, and it is analytic in $(a,E)$.
For counts $\mathbf c=(c_1,\dots,c_r)$ start with $(x_0,E_0)=(a,E)$ and shoot to the right. Let $\mathcal D_{\mathbf c}$ be the set of $(a,E)$, $0<a<R$, for which all $x_j$ exist, $x_r<R$, and $E_0,\dots,E_{r-1}>0$. It is open, and $b_{\mathbf c}=x_r$ is analytic on it. An occupied bin has $E_l=H^2+2H(f(a)-\bar f)>0$. So stationary chains of minimizers with occupied bins in $(0,R)$ belong to $\mathcal D_{\mathbf c}$.

> **Lemma M\*.** On $\mathcal D_{\mathbf c}$, $\dfrac{\partial x_j}{\partial E}<0$ for $1\le j\le r$, and $\dfrac{\partial E_j}{\partial E}>0$ for $0\le j\le r-1$.

*Proof.* Let $\delta_j=-\partial x_j/\partial E$, $\dot E_j=\partial E_j/\partial E$ and $J_j=x_j\dot E_j-2E_j\delta_j$. Let $g=-\psi'$, and for a bin $\Gamma_1=g(a)-\bar g$, $\Gamma_2=\bar g-g(b)$. The identities (4.1) and (4.2) of [HT] are algebra and hold for every $C^1$ function $f$. I rederived them. For a bin with state $(\delta,J)$ at $a$ and $(\delta',J')$ at $b$
$$
J'=J-2H(\Gamma_1\delta+\Gamma_2\delta'),\qquad
\delta'=\frac ba\,\delta\Bigl(1-\frac{h\Gamma_1}{bA}\Bigr)+\frac{Jh}{2HaA}.
$$
$\psi$ is concave, so $g$ is nondecreasing, and **$\Gamma_1\le0$ and $\Gamma_2\le0$**. (In a tail both are at least $0$, and this is the difficulty there.) At the start $\delta_0=0$ and $J_0=a>0$. So by induction $\delta_j>0$ for $j\ge1$ and $J_j\ge J_{j-1}>0$. Finally $x_j\dot E_j=J_j+2E_j\delta_j>0$ if $E_j>0$. $\square$

*The common domain is connected.* Let $(a,E)\in\mathcal D_{\mathbf c}$. If $E$ grows, the $x_j$ decrease and the $E_j$, $j<r$, increase. So $x_r<R$ and $E_j>0$ remain true. Bins have length at least $\gamma/\sqrt E$, since $H\le\sqrt{E_l}\le\sqrt E$. So the chain does not degenerate at a finite $E$, and the whole ray $\{a\}\times[E,\infty)$ lies in $\mathcal D_{\mathbf c}$. For fixed $a$ and $E\to\infty$ the chain shrinks to $a$, so each section is not empty. By compactness of $[a_1,a_2]\subset(0,R)$ two points of $\mathcal D_{\mathbf c}\cap\mathcal D_{\mathbf c'}$ are joined by a path up, across and down.

*Different counts give different functions.* Let $\mathbf c\ne\mathbf c'$ have the same sum, and suppose $b_{\mathbf c}\equiv b_{\mathbf c'}$ on the common domain. Fix $0<l_1<l_2<r$ and let $s\to0$ (in [HT] $s\to\infty$). Then $y=\psi(s)\to0$, because $f$ is integrable. As $\theta\to1$, $f(su)/f(s)\to\frac1u$ in $C^1$, locally uniformly on $(0,\infty)$. These are the only facts on $f$ that [HT, section 4.4] uses. The chains on $[sl,sr]$ lie in $(0,R)$ for small $s$. With $S=\sum\gamma_i$, $p_i=\frac1S\sum_{j\le i}\gamma_j$ and $t_i=l+(r-l)p_i$, the critical chain has the loss
$$
sL_{\mathbf c}=\frac{(S-y\int_l^r\varphi_s)^2}{r-l}-y^2\bigl(K_{\mathbf c}(l,r)+o(1)\bigr),\qquad K_{\mathbf c}=\sum_i\frac{\ln^2(t_i/t_{i-1})}{t_i-t_{i-1}},\qquad\varphi_s(u)=\frac{f(su)}{f(s)}.
$$
By Lemma M\* $b_{\mathbf c}(sl,\cdot)$ is strictly decreasing. So the two critical chains have the same left energy, which is $\partial_lL$. So $K_{\mathbf c}-K_{\mathbf c'}$ does not depend on $l$. It tends to $0$ as $l\uparrow r$. So $K_{\mathbf c}\equiv K_{\mathbf c'}$, and the logarithmic singularities at $\frac l{r-l}=-p_i$, with coefficients $\frac1{p_i-p_{i-1}}+\frac1{p_{i+1}-p_i}>0$, give $\mathbf c=\mathbf c'$. This is a contradiction.

*Ties.* Let $P,Q$ be minimizers with common knots at observations $a<b$ in $(0,R)$ and occupied bins between them. Cut at all common knots at observations. By section 5.2 all other knots are stationary, and by (A1) $E_P(a+)=E_Q(a+)=E$. So $b=b_{\mathbf c}(a,E)=b_{\mathbf c'}(a,E)$. If $\mathbf c\ne\mathbf c'$, then $(a,E)$ lies in the zero set of an analytic function that is not identically zero on a connected open set. This is a null set, and so is its image under the $C^1$ map $(a,E)\mapsto(a,b_{\mathbf c}(a,E))$. Two observations have a joint density, and there are finitely many cases for each $n$. So almost surely $\mathbf c=\mathbf c'$, and $P=Q$ on $[a,b]$.

*Count.* $K$ is chosen inside $(0,R)$. By (2.3) heights do not increase away from the pole. So all bins before the last but one forced knot are occupied, by Step 5 of [count-gap-referee.md](count-gap-referee.md). If no bin contains $[0,x_+]$ or $K$, all minimizers agree between the first and the last but one decoupling block of the row. Block number $i$ from either end is outside this range with probability at most $Ce^{-c\sqrt i}$, by [T, Lemma 6]. Its count has $L^3$ norm at most $C\sqrt{y_j}\le C_fn^{1/3}$. With the core the norm of the difference is at most
$$
C_fn^{1/3}+C\omega^6 .
$$
For fixed $n$ the blocks and guards depend on data in $(0,\kappa_-)$ only, which has probability at most $1-c$. The other event has probability $Cn^{-9}$, times $C\sqrt n$. $\blacksquare$

*End of the proof of Theorem G.* Add the parts as in [CG, section 4.3]. Two minimizers differ outside the flat intervals by at most $Z_n$ bins, with $\|Z_n\|_2=o(\sqrt n)$. The flat part is [NL, (3.3)], which holds next to poles by section 3.5. $\blacksquare$

*Numerical checks.*

* The identities and Lemma M\* for $f=1/(x\log^A(1/x))$, $1.05\le A\le5$, $10^{-60}\le a\le10^{-4}$, chains of up to 5 bins, 50 digits. In 1446 bins no sign was violated. The derivatives agreed with difference quotients up to $10^{-17}$.
* The difference of the right ends of two chains with the same start, divided by $sy^2$, for $A=2$, $l=1$, $S=1$, $s^2E=1$. The second chain is a single bin. The limit is computed from $K$.

| $\gamma$ | $s=10^{-10}$ | $s=10^{-100}$ | $s=10^{-1000}$ | $s=10^{-10000}$ | Predicted limit |
|---|---:|---:|---:|---:|---:|
| $(\frac13,\frac23)$ | $0.03050$ | $0.03477$ | $0.03521$ | $0.03525$ | $0.03526$ |
| $(\frac23,\frac13)$ | $0.02098$ | $0.02360$ | $0.02386$ | $0.02389$ | $0.02389$ |
| $(\frac13,\frac13,\frac13)$ | $0.03488$ | $0.03960$ | $0.04008$ | $0.04013$ | $0.04013$ |

### 5.6 What is missing

* **Infinite ends without (S)** rest on [HT, Theorem B]. I did not referee its Lemma M.
* **Other o-minimal structures.** A critical pole without (S) at which $f$ is not analytic is open, for the reason in [HT, section 4.7]: the zero set of $b_{\mathbf c}-b_{\mathbf c'}$ might contain an open set.
* **Not tame.** Regular poles without (S) and with oscillating $\theta$ are open for the gap. Theorem 2\* does cover them for the normal limit.
* Sections 2 and 5 are my own proofs. Nobody else has checked them.

## 6. What I could not check

* The proofs inside [H1], [D], [L] and [H]: the window limit, the probability of the shape, and the envelope. I read [H1, sections 1 to 7] only to see what they assume on $f$, and the envelope in [H, section 1] only to see that it is local.
* [T, Lemmas 1 and 3] and [A, Lemma F]. I checked that they are local, and did not rederive all constants.
* The simulations in section 8 of the note. I did not repeat them. They do not test $a\le2$, as the note says.
* The two quoted facts on analyticity in [HT, section 4.6], and the o-minimal theorems quoted in [NL].

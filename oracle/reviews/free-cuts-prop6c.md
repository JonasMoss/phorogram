# Second check: Proposition 6(c) of free-cuts.md for $a,b>1$

By an AI agent. I am not the author of the proof.

**Verdict: correct.** The proof in section 2 of [free-cuts-referee.md](free-cuts-referee.md) is complete up to small wording. No step fails. The part for $a,b<1$ in the note is also correct.

I found nothing of high or medium severity. I add four things, all proved below:

* a shorter proof, which also gives that the optimal histogram is unique (section 2),
* the converse, so there is a true "if and only if" for the pattern $A=\{j\}$ (section 3),
* that the condition $x^*(a,b)=\frac jn$ is not empty near $(1,1)$, and is one curve there (section 4),
* Theorem 3 of the note for Beta$(a,a)$ with $a\downarrow1$ (section 5).

Nobody has checked these four.

**Notation.** As in the proof: $a'=a-1$, $b'=b-1$, $\kappa=a'+b'$. $[l,r]=\{f\ge\frac M2\}$ is the best interval, $h=r-l$, $z=l+\frac jnh$, $\epsilon=\|f-1\|$. $A$ is the set of section 1 of the note. $J_i=[\frac in-2\epsilon,\frac in+2\epsilon]$. "For small $\kappa$" depends on the sample, as in Theorem 2.

## 1. Findings, by severity

### 1. The statement does not say that such $(a,b)$ exist. Severity: minor, repaired

*Place.* Proposition 6(c), and the box in section 2 of the report. Both let $(a,b)\to(1,1)$ with $x^*(a,b)=\frac jn$. For $a,b>1$ nobody shows that there are such points near $(1,1)$. The proof shows only that each such sequence has the limit direction of the formula. The note then speaks of "the curve $x^*=x$".

*Repair.* Section 4 below.

### 2. "$\frac\alpha\beta$ increases from $0$ to $\infty$" was only checked numerically. Severity: minor, repaired

*Place.* The direction formula at the end of section 5 of the note, and section 4 of the report.

*Repair.* Let $\alpha,\beta>0$ and $\psi(x)=\alpha x\log x-\beta(1-x)\log(1-x)$. $\psi''=\frac\alpha x-\frac\beta{1-x}$ changes sign once, from $+$ to $-$. $\psi=0$ at $0$ and $1$, and $\psi'\to-\infty$ at both ends. So $\psi<0$ near $0$ and $\psi>0$ near $1$, and $\psi$ is first convex and then concave. So $\psi$ has exactly one zero in $(0,1)$, and it changes sign there. So $g(x)=\frac{(1-x)\log(1-x)}{x\log x}$ takes each value in $(0,\infty)$ exactly once. $g$ is continuous with limits $0$ at $0$ and $\infty$ at $1$. So it is strictly increasing. $\square$

### 3. Three reasons are left out. Severity: wording

* *No empty bin in the middle.* "The argument of section 4 applies" needs that the two ends of the empty bin are not observations. This is so. Both have count $j$, so they are in $J_j$, and $J_j$ contains no observation for small $\kappa$. The argument also needs $H\to1$ and $\bar f\to1$ on the two occupied bins. This holds, because their lengths tend to $\frac jn$ and $1-\frac jn$.
* *The probability.* Take any sequence $(a_k,b_k)\to(1,1)$ as in the statement. For almost every sample with $A=\{j\}$ there is a tie for all large $k$. The event $A=\{j\}$ does not depend on $k$ and has the probability $b_jb_{n-j}/u_n$. The claim is Fatou's lemma. One sentence on this would help.
* *The bound $a',b'\ge c\kappa$ is not used in the rest of the proof.* The case $l'\le2\sqrt l$ needs only $a'\to0$ and $l\le e^{-c/a'}$. So no uniformity in the direction is hidden there. The bound is needed only for the direction formula. (The shorter proof below does use it.)

### 4. Text to change in the note. Severity: wording

The first paragraph says that this case has "no second check". The end of section 5 refers to the report for $a,b>1$. Both can now refer to this file. The remark in section 6 on Beta$(a,a)$ covers $a\uparrow1$ only. Section 5 below gives $a\downarrow1$.

## 2. A shorter proof

It replaces the paragraphs "Excess over one bin" and "$s_1\ge\omega d^2$". It proves more.

> **Proposition A.** Let $0<j<n$ and $A=\{j\}$. Let $(a,b)\to(1,1)$ with $a,b>1$ and $x^*(a,b)=\frac jn$. Then for small $\kappa$ the optimal histogram is unique. It is $\frac1h$ on $[l,r]$ and $0$ elsewhere. The minimizers are $\{0,l,r,1\}$ and $\{0,l,z,r,1\}$, up to cuts inside empty bins. So $m^-=1$ and $m^+=2$.

*Proof.* I take from the old proof: $M\to1$, $l\to0$, $r\to1$, $a',b'\ge c\kappa$ with $c>0$. By Theorem 2, part 1, $m^+=2$, and all counts at knots are $0,j,n$. By finding 3 a minimizer with two occupied bins has the bins $[u,t)$ and $[t,w)$ with $u,\ 1-w,\ |t-\frac jn|\le2\epsilon$.

*The box.* Let $I$ be the set of $x$ to the left of the mode of $f$ with $0.4\le f(x)\le0.6$. Let $I'$ be the same set to the right of the mode. The mode is $\frac{a'}\kappa\in[c,1-c]$, and $f$ is strictly monotone on each side of it. So $I$ and $I'$ are intervals. $f\to1$ uniformly on compact subsets of $(0,1)$. So $I$ shrinks to $0$ and $I'$ to $1$. Let $\eta=\max(2\epsilon,|z-\frac jn|)$, which tends to $0$, and
$$
Q=I\times[\tfrac jn-\eta,\tfrac jn+\eta]\times I'.
$$
Let $\Lambda(u,t,w)$ be the loss of the partition with the bins $[u,t)$, $[t,w)$ and the shares $q_1=\frac jn$, $q_2=1-\frac jn$. Let $h_i,H_i,\bar f_i$ belong to these bins.

*$\Lambda$ is strictly convex on $Q$ for small $\kappa$.* We have $\partial_u\Lambda=H_1^2-2H_1\bar f_1+2H_1f(u)$. So $\partial_u^2\Lambda=2H_1f'(u)+O(1)$. On $I$ we have $x^{a'}\le0.7$ for small $\kappa$, so $\frac{a'}x\ge a'e^{c_0/a'}$ with $c_0=\log\frac{10}7$, and
$$
f'=f\Bigl(\frac{a'}x-\frac{b'}{1-x}\Bigr)\ge0.4\bigl(a'e^{c_0/a'}-2b'\bigr)\to\infty .
$$
So $\partial_u^2\Lambda\to\infty$ uniformly on $Q$, and likewise $\partial_w^2\Lambda\to\infty$. $\partial_u\partial_t\Lambda$ and $\partial_t\partial_w\Lambda$ are bounded, and $\partial_u\partial_w\Lambda=0$. Near $\frac jn$ we have $f\to1$ and $f'\to0$ uniformly, and $\bar f_i\to1$, $H_i\to1$ on $Q$. So
$$
\partial_t^2\Lambda\to\frac2{q_1}+\frac2{q_2}>0 .
$$
So the second derivative of $\Lambda$ is positive definite.

*The minimizer is a critical point in $Q$.* Its knot $u$ has count $0$ and $u\le2\epsilon$, so it is not an observation. If $u=0$, the derivative of the loss for a move to the right is $H_1^2-2H_1\bar f_1+2H_1f(0)\to-1$, since $f(0)=0$. This contradicts minimality. So $u>0$ and $\partial_u\Lambda=0$. Hence $f(u)=\bar f_1-\frac{H_1}2\to\frac12$, and $u\in I$. In the same way $w\in I'$ and $\partial_w\Lambda=0$. $t\in J_j$ is not an observation, so $\partial_t\Lambda=0$.

*$(l,z,r)$ is a critical point in $Q$.* By $\gamma(z)=0$ both bins of $\{0,l,z,r,1\}$ have the mean $\bar f$ and the height $H=\frac1h$ of $[l,r]$. So $\partial_t\Lambda=0$. By the proof of Lemma 4, $f(l)=f(r)=\frac M2=\bar f-\frac H2$. So $\partial_u\Lambda=\partial_w\Lambda=0$. $\frac M2\to\frac12$, so $(l,z,r)\in Q$.

A strictly convex function on a convex set has at most one critical point. So $(u,t,w)=(l,z,r)$. The two heights are equal, so $\{0,l,r,1\}$ is a minimizer too. It is allowed, since all observations are in $(l,r)$ for small $\kappa$. By Lemma 4 it is the only one with one occupied bin. $\square$

## 3. The converse

> **Proposition B.** Let $0<j<n$ and $A=\{j\}$. Let $(a,b)\to(1,1)$ with $a,b>1$, or with $a,b<1$. For small $\kappa$ (depending on the sample) $m^+=2$, and $m^-=1$ if and only if $x^*(a,b)=\frac jn$.

*Proof.* "If" is Proposition 6(c). "Only if": let $m^-=1$. For small $\kappa$ all observations are in $(l,r)$. By Lemma 4 the only minimizer with one occupied bin is the best interval. (For $a,b<1$ it is $[0,1]$.) Its function $A_H$ takes the value $\frac jn$ at $z=l+\frac jn(r-l)$. By (3.1) $z\in J_j$. So $z$ is not an observation, and exactly $j$ observations are to the left of $z$. So $z$ is a meeting. By Proposition 1 $\gamma(z)=0$. By Lemma 4(c) $\gamma$ has only one zero inside, so $x^*=\frac jn$. $\square$

*Consequence for $n=2$.* If $A=\emptyset$, then $m^+=1$ and there is no tie. So for $a,b>1$ the probability of $m^+\ne m^-$ tends to $\frac12$ along $a=b$, and to $0$ along every sequence with $a\ne b$. (By section 4, $x^*=\frac12$ only for $a=b$ near $(1,1)$.)

*For $n\ge3$* other patterns $A$ can add ties. Theorem 2, part 2, decides many of them. For $j=1$ and $n=3,4$ no other pattern has a point on a chord for the limit direction. The numbers are $\psi(\frac23)=0.167$ for $n=3$, and $\psi(\frac12)=0.131$, $\psi(\frac34)=0.212$ for $n=4$, with $\beta=1$. So there the bound in 6(c) is the limit: $0.2222$ and $0.1406$. For $n=4$, $j=2$ the pattern $\{1,2,3\}$ adds $0.09375$, and the bound is not the limit.

## 4. The curve

> **Lemma C.** Let $x_0\in(0,1)$. For all small $\kappa>0$ there is exactly one $\theta\in(0,1)$ with $x^*(1+\kappa\theta,1+\kappa(1-\theta))=x_0$. For $\kappa\to0$ it tends to $\theta_0$, where $\frac{\theta_0}{1-\theta_0}=\frac{(1-x_0)\log(1-x_0)}{x_0\log x_0}$. It is an analytic function of $\kappa>0$.

*Proof.* Put $a'=\kappa\theta$, $b'=\kappa(1-\theta)$, $z=l+x_0h$, and
$$
G_\kappa(\theta)=\tfrac1\kappa\gamma(z)=\tfrac1\kappa\bigl(F(z)-F(l)-x_0(F(r)-F(l))\bigr).
$$
By Lemma 4(c) $x^*=x_0$ exactly if $G_\kappa(\theta)=0$. If this holds along a sequence $\kappa\to0$, then $\theta\to\theta_0$, by the step "The strips" of the proof with $x_0$ in place of $\frac jn$. So only $\theta\in[c,1-c]$ matters for small $\kappa$, with some $c>0$ that depends on $x_0$ and $c<\theta_0<1-c$.

*Existence.* $F(x)=x+\kappa\bigl(\theta x\log x-(1-\theta)(1-x)\log(1-x)\bigr)+O(\kappa^2)$ uniformly, and $l,1-r=o(\kappa)$. So on $[c,1-c]$ $G_\kappa(\theta)\to\theta x_0\log x_0-(1-\theta)(1-x_0)\log(1-x_0)$ uniformly. The limit is strictly decreasing in $\theta$ with the zero $\theta_0$. So $G_\kappa$ has a zero.

*Uniqueness.* I show that $\partial_\theta G_\kappa\to x_0\log x_0+(1-x_0)\log(1-x_0)<0$ uniformly on $[c,1-c]$. First, $\partial_\theta f=\kappa f\,(\log x-\log(1-x)+O(\kappa))$. Differentiate $\int_l^r(2f-M)=1$. The boundary terms vanish, so $\partial_\theta M=O(\kappa)$. Differentiate $2f(l)=M$. Since $\log l=O(\frac1\kappa)$, $\partial_\theta f(l)=O(1)$. So $\partial_\theta l=O(1/f'(l))$, and $f'(l)\ge c'\kappa e^{c'/\kappa}$. So $\partial_\theta l=o(\kappa)$, and in the same way $\partial_\theta r=o(\kappa)$. So $\partial_\theta\gamma(z)$ is $(\partial_\theta F)(z)-(1-x_0)(\partial_\theta F)(l)-x_0(\partial_\theta F)(r)$ up to $o(\kappa)$. The last two terms are $o(\kappa)$, since $l\to0$ and $r\to1$. And
$$
\tfrac1\kappa(\partial_\theta F)(z)\to\int_0^{x_0}\bigl(\log t-\log(1-t)\bigr)dt=x_0\log x_0+(1-x_0)\log(1-x_0).
$$
So $G_\kappa$ is strictly decreasing on $[c,1-c]$ and has one zero. Analyticity is the implicit function theorem, since $l,r$ are analytic by Lemma 4. $\square$

For $x_0=\frac12$ this zero is $\theta=\frac12$, so $x^*=\frac12$ only for $a=b$ near $(1,1)$.

## 5. Theorem 3 for Beta$(a,a)$, $a\downarrow1$

The report says that "the strips at the ends need a word". The argument of section 2 is enough.

> **Proposition D.** Let $n$ be even and $a\downarrow1$. For Beta$(a,a)$ $\liminf\Pr(m^+\ne m^-)\ge P_n$.

*Proof.* Let $A$ be symmetric with $\frac n2\in A$, and $\kappa$ small. A minimizer with $m^+=1+|A|$ occupied bins has the knots $u$, $t_i$ for $i\in A$, and $w$. There is no empty bin between occupied bins, as in finding 3. As in section 2 no knot is an observation, $u>0$, $w<1$, $f(u)\to\frac12$, $f(w)\to\frac12$. So the minimizer is a critical point in a symmetric box $Q$ as in section 2, with one interval around $\frac in$ for each $t_i$. The second derivatives in the $t_i$ tend to those of $\sum q_k^2/h_k$ at $h_k=q_k$, where $q_k$ are the shares and $h_k$ the lengths. This form is $\sum\frac{2(\Delta\tau)^2}{q_k}$, where $\tau$ are the moves of the knots and $\tau=0$ at the ends. It is positive definite. The second derivatives in $u$ and $w$ tend to $\infty$, and the mixed ones are bounded. So the loss is strictly convex on $Q$. The reflection keeps $Q$, the loss and the counts. So the only critical point is symmetric, and its knot with count $\frac n2$ is $\frac12$. The two bins next to it are mirror images, so they have the same height. So $m^-<m^+$. Now use Fatou's lemma. $\square$

## 6. What I checked and found right

I rederived all of this by hand.

**Setting.** Theorem 2, part 1, for a sequence $(a,b)\to(1,1)$ in place of $\kappa\to0$. It needs only $\epsilon\to0$. (4.1) for $A=\{j\}$: the probability is $b_jb_{n-j}/u_n$. (2.1) and the energy at a knot. Lemma 4 (a), (b), (c).

**The strips.**

* $M\to1$: $\int(2f-M)_+$ is decreasing in $M$ and tends to $2-M$ for $0<M<2$.
* $f$ is bounded by $\frac1{B(a,b)}\to1$, and $f\to1$ uniformly on compact subsets of $(0,1)$ only. So $l\to0$, $r\to1$, $l^{a'}\to\frac12$, $(1-r)^{b'}\to\frac12$. Both strips are at most $e^{-c/\kappa}$.
* The expansion of $F(x)-x$ is uniform in $x$ and in the direction, since $\log B=-(a'+b')+O(\kappa^2)$ and $\log^2x$ is integrable. So $\psi(\frac jn)=0$ in the limit, also if one of $\alpha,\beta$ could be $0$. This excludes $\alpha=0$ and $\beta=0$.

**The assumed shape.** No shape is assumed beyond what Theorem 2 gives. One minimizer with two occupied bins is enough for $m^-=1$. $l'=0$ and $r'=1$ are allowed in the argument. Several empty bins at an end change nothing. The knots $l',t,r'$ need not be stationary. The bounds by $2\epsilon$ come from (3.1), and $\epsilon=O(\kappa)$.

**The excess.** $H_i(q_i-2P_i)=-Mq_i+H_i(q_i-G_i)$. $q_1-G_1=s_1-\delta$ and $q_2-G_2=s_2+\delta$. The formula $H_1s_1+H_2s_2+\delta(H_2-H_1)$ and its signs. $H_1-\frac1h=c_1(d-\tau)$, $H_2-\frac1h=c_2(\tau+e)$, with $c_1\to\frac nj$, $c_2\to\frac n{n-j}$. $\vartheta\to2-1=1$. The minimum over $\tau$ is $-\vartheta\frac{(c_2e-c_1d)^2}{4(c_1+c_2)}\ge-\frac\vartheta4(c_1d^2+c_2e^2)$.

**The bound $s_1\ge\omega d^2$.** $s_1\ge0$ on both sides of $l$. First case: $f(\sqrt l)\to2^{-1/2}$ and $2\cdot2^{-1/2}-1>0.4$. $l'-\sqrt l\ge\frac{l'}2$ and $0<d\le l'\le2\epsilon$. This gives $\frac{0.1}\epsilon d^2$. Second case: $f$ is concave for $a',b'\ge0$, $a'+b'\le1$. The slope on $[0,2\sqrt l]$ is at least the slope at $2\sqrt l$, and this tends to $\infty$ because $\sqrt l\le e^{-c/a'}$. $\int_l^{l'}2\omega_1(x-l)dx=\omega_1d^2$ for both signs of $l'-l$. The two cases cover all $l'\ge0$.

**The end.** $H_1,H_2\to1$. The excess is at least $(\frac\omega2-C_n)(d^2+e^2)$ with a fixed $C_n$. So it is not negative. $m^+=2$ by Theorem 2.

**The case $a,b<1$ in the note.** $f\ge\frac1B\to1$, since both exponents are negative. $f\in L^2$ and $\epsilon\to0$, although $f$ has poles. The energy at an end of an empty bin is at least $1-o(1)$, so there are no empty bins, also not at the ends. The best interval is $[0,1]$, so $z=\frac jn$ and $\gamma(z)=0$. The factor in (2.1) is positive because $\frac{\gamma(t)}{t-z}\ge\min f-1>-\frac12$. It even follows that $t=z$. **I found no problem there.**

## 7. Numerical check (computed, not proved)

*Method.* For each sample and each of the $2^{n-1}$ patterns of occupied bins, dynamic programming gives the best knots on a grid with the observations, with empty bins allowed at every place. The grid is logarithmic at the ends, down to $e^{-4/a'}$ and $e^{-4/b'}$. Then the free knots are solved from the exact equations with 60 digits. $F$ comes from its power series. A knot at an observation is released if its force allows a better place. $b$ is solved from $x^*(a,b)=\frac jn$ with 60 digits. A tie means that patterns with different numbers of bins have losses within $10^{-35}$. This does not depend on a grid.

*Why the release matters.* My first version did not have it. It then missed ties if an observation was closer to $z$ than the grid was. The loss differences were about $10^{-5}$, so they were easy to see.

**Ties among samples with $A=\{j\}$ and $x^*(a,b)=\frac jn$.**

| $n,j$ | $a=1.2$ | $a=1.05$ | $a=1.01$ | $a=1.003$ |
|---|---:|---:|---:|---:|
| $2,1$ (symmetric) | 99/100 | 100/100 | 150/150 | 150/150 |
| $4,2$ (symmetric) | 61/100 | 89/100 | 146/150 | 149/150 |
| $3,1$ | 77/100 | 95/100 | 148/150 | 149/150 |
| $4,1$ | 52/100 | 82/100 | 146/150 | 149/150 |
| $5,2$ | | 50/60 | 58/60 | |

The shares tend to $1$, as claimed. The values of $b$ for $a=1.05$ are $1.0682393$ ($3,1$), $1.0813583$ ($4,1$), $1.0600334$ ($5,2$).

* For $a\le1.05$ the best partition with two bins had the loss $-M$ within $10^{-60}$ and $t=z$ within $10^{-60}$, in all samples of the table where its grid loss was within $2\cdot10^{-4}$ of the best one. (Only such patterns were solved exactly.) The missing ties are samples for which $\kappa$ is not small enough, so that a partition with more bins is better.
* For $a=1.2$ I looked at the samples with $n=2$, and with $n=4$, $j=1$, where the best partition with two bins is not at $(l,z,r)$. There are 1 and 6 of them. In 6 of the 7 the last observation is to the right of $r$, so the best interval is not allowed. In the other one an observation is within $0.002$ of $z$.
* *Controls.* With $b$ larger by $10^{-4}$ there was no tie in 50 samples for each of $(2,1),(3,1),(4,1),(4,2)$. The least differences of the losses were $2\cdot10^{-9}$ to $4\cdot10^{-9}$. For Beta$(1.05,1.0813298)$, where $F(\frac14)=\frac14$ but $x^*=0.25015$, there was no tie in 60 samples with $n=4$. The least difference was $1.7\cdot10^{-10}$. So a tolerance of $10^{-8}$ on the loss would report false ties here.
* *All samples, not only $A=\{j\}$, $a=1.02$.* $n=2$: ties in 216 of 400, exactly for $A=\{1\}$ (limit $0.5$). $n=4$, $j=1$: ties in 37 of 250, all among the 40 samples with $A=\{1\}$ (limit $0.1406$).
* *Patterns, Beta$(1.01,1.01)$, $n=4$.* Ties in 74 of 75 samples with $A=\{2\}$, in 75 of 75 with $A=\{1,2,3\}$, and in 0 of 75 for each of $\{1,2\}$, $\{1,3\}$, $\{2,3\}$. This fits Proposition D and the limit $P_4=0.1875$.
* *The excess formula.* The identity held within $10^{-57}$ at up to 1500 random $(l',t,r')$ for each of six triples $(a,j,n)$ with $a$ from $1.01$ to $1.2$. $l'$ and $1-r'$ were taken from far below $l$ and $1-r$ up to $2\kappa$. The excess was always positive. The least $s_1/d^2$ was $3.4$ for $(1.05,1,4)$ and $20$ for $(1.01,1,4)$, so it grows as claimed.

The program solves for critical points near the best grid partition of each pattern. So it could miss another basin with almost the same loss. In one sample ($n=5$, $a=1.05$) the solver failed for one pattern that was near the best on the grid. This sample is in the table.

## 8. What I could not check

* How small $\kappa$ must be for a given sample. The proofs give no rate.
* "Exactly if" in Proposition 5 for $(a,b)$ away from $(1,1)$. This is still numerical only.
* The limit of $\Pr(m^+\ne m^-)$ for $n\ge5$ along $x^*=\frac jn$. I expect that other patterns give no more ties for $a\ne b$, but I did not prove it.
* I did not check the other parts of the report, in particular its section 3 (Theorem 8). I did not read the Lean files.

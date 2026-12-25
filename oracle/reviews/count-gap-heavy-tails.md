# Referee report: dropping (S) for heavy tails (count-gap-referee.md, section 2)

*By an AI agent. Section 4 was [refereed](count-gap-tame-referee.md) later: correct. That report also has better references for section 4.6 and a shorter proof of Lemma M.*

**Verdict: correct. The repairs are small, and I give them.** Proposition A of [count-gap-referee.md](count-gap-referee.md), section 2, is proved. So (S) is not needed in Theorem 1 of [count-gap.md](../notes/count-gap.md) for tails proportional to $1/(x\log^ax)$, every $a>1$.

**It extends.** The proof there needs an analytic continuation of the tail down to a pole at a finite point. This can be avoided. Theorem B below only needs that $f$ is analytic near infinity. With it (S) can be dropped for every bounded density that is tame in the standard structure of [normal-limit.md](../notes/normal-limit.md). For other o-minimal structures it can be dropped if the tail is analytic near infinity. Theorem B is my own proof, and nobody has checked it.

| Statement | Status |
|---|---|
| Proposition A | Proved. I rederived every step |
| Theorem B: analytic tails with $xf'/f\to-1$ | Proved here, not checked by anyone else |
| (S) dropped for all bounded densities, tame in the standard structure | Proved here, given two quoted facts on analyticity (section 4.6) |
| The same for every o-minimal structure | Open. Section 4.7 says what is missing |
| $m^+=m^-$ almost surely | Not claimed, and not proved |

[T] = [variance-tails.md](../notes/variance-tails.md), [V] = [variance-general.md](../notes/variance-general.md). Their results are taken as given.

## 1. What is claimed, and what is proved

**Claim of section 2 there (Proposition A).** Let $\tilde f$ be analytic, positive, strictly decreasing and convex on $(z,\infty)$, $z>-\infty$, not integrable at $z$. Let $b\tilde f(b)\to0$ and $\tilde f(bu)/\tilde f(b)\to1/u$ with derivatives. Let $f=\tilde f$ on a regular end. Then the count difference of two minimizers in the outer part has $L^2$ norm at most $C_fn^{1/3}$, for all minimizers at once, in both models. So (4.1) and (S) are not needed for this end.

**The probability zero statement inside it.** Fix $n$. Almost surely, any two minimizers with common knots at two observations $a<b$ of the end, with all bins in $[a,b]$ occupied, agree on $[a,b]$.

This says nothing about the part before the first or after the last common knot at an observation. So "ties have probability zero in the far tail" is too strong as a summary. The proof does not need more. The rest is bounded in norm, not excluded.

**What I prove in addition.**

> **Theorem B.** Let $f$ be a bounded density with a regular end at $+\infty$. Let $\psi(x)=xf(x)$. Suppose that near infinity $f$ is real analytic, $\psi$ is decreasing and convex, and $x\psi'/\psi\to0$, $x^2\psi''/\psi\to0$. Then the probability zero statement and the bound $C_fn^{1/3}$ hold for this end, if $K_E$ is chosen far enough out. The same holds at $-\infty$.

> **Corollary C.** Theorem 1 of count-gap.md, and its corollary on visible bins, hold without (S) for every bounded tame density whose infinite ends without (S) are analytic near infinity. In the standard structure all are.

## 2. Findings, by severity

### 1. Scope: the continuation to a pole is not needed. Improvement

*Place.* Proposition A, hypothesis on $(z,\infty)$, and "What stays open".

*Problem.* The hypothesis is only there to make the domain $(z,\infty)\times\mathbb R$ of $a_{\mathbf c}$ connected. A tame tail need not have such a continuation. If the continuation stops at a finite point without a pole, the chain can leave the domain, and connectedness is not clear.

*Repair.* Shoot from left to right. Then a chain can only stop because its energy reaches zero. Section 4 proves that the domain is still connected.

### 2. Step 3: the expansion is differentiated in $r$. Minor

*Place.* "and this may be differentiated in $r$".

*Problem.* The statement is true, since the remainder is smooth in $l,r,y$ uniformly. But no reason is given.

*Repair.* No derivative is needed. Let $\Delta L(l,r)$ be the difference of the two losses. The energies at the right end agree, so $\partial_r\Delta L=0$ for $l<r_1\le r\le r_2$ and large $b$. So $\Delta L(l,r)=\Delta L(l,r')$. Divide by $y^2$ and let $b\to\infty$: $\Delta K(l,r)=\Delta K(l,r')$. Now let $r'\downarrow l$. Then $\Delta K\equiv0$. Only $C^1$ convergence of $\tilde f(bu)/\tilde f(b)$ is used.

### 3. Step 3: why the two energies at the right end agree. Minor

*Place.* The remark in brackets on strict monotonicity.

*What to add.* Let $E_{\mathbf c},E_{\mathbf c'}$ be the right energies of the two critical chains on $[bl,br]$. Then $a_{\mathbf c}(br,E_{\mathbf c})=bl=a_{\mathbf c'}(br,E_{\mathbf c'})$. By the assumption $a_{\mathbf c}\equiv a_{\mathbf c'}$ this is $a_{\mathbf c}(br,E_{\mathbf c'})$. Both $b^2E$ are close to $S^2/h^2$. There, for small $y$, $b^{-1}a_{\mathbf c}$ is $C^1$ close to $r-S/\sqrt{b^2E}$, which has positive slope in $E$. So $E_{\mathbf c}=E_{\mathbf c'}$.

### 4. Step 4: "dimension at most one". Minor

*Repair.* It is simpler to say this. The zero set $Z$ of a nonzero analytic function on a connected open set in the plane is a null set. The map $(b,E)\mapsto(a_{\mathbf c}(b,E),b)$ is $C^1$ from the plane to the plane, so it maps $Z$ to a null set. No structure of $Z$ is used.

### 5. Step 5: fewer than two decoupling blocks. Minor

*What to add.* If there are none or only one, all blocks are "left". The bound still holds. Block $j$ is left only if there is no decoupling block before it, or at most one after it. Each event has probability at most $Ce^{-c\sqrt i}$, $i$ the distance to the start or to the end. The $L^3$ norms are those of the envelope of [V, Lemma 1], so they hold for all minimizers at once, and the bound uses only data beyond $\kappa_-$.

### 6. Wording of the summary in count-gap.md, section 6. Minor

"Ties between different counts have probability zero there too" should read "between two common knots at observations". A partition of the whole line with no knot at an observation can still tie with positive probability for a special $f$. Such ties do not matter for Theorem 1.

## 3. What I checked in Proposition A and found right

* **Step 1.** The force of any minimizer with a knot at $x_i$ equals $\partial_iV$, zero or not. The exchanged partition is a minimizer with this knot. So $E_P(b-)=E_Q(b-)$, and then also $E_P(b+)=E_Q(b+)$. The null set does not depend on $P,Q$. Unbounded bins have $E=0$ and do no harm.
* **What is analytic in what.** For fixed counts, the left end $a_{\mathbf c}$ is a function of the right end $b$ and the energy $E$ there. $\partial_aE_B(b)=\frac{2H}{b-a}(H+f(a)+f(b)-2\bar f_B)>0$ by convexity (trapezoid rule). $E_B(b)$ runs from $-\infty$ to $+\infty$. So each bin is found uniquely, and the implicit function theorem gives an analytic function on $(z,\infty)\times\mathbb R$, which is connected.
* **Nondegenerate knots are not needed.** No second derivative of the loss enters, because a chain is found by an initial value problem.
* **The space is not cut into pieces.** The order of the observations, left or right counts at $a$ and $b$, the index of $a$ and $b$, and which partition is optimal do not enter the equation $a_{\mathbf c}(b,E)=a_{\mathbf c'}(b,E)$. They only give finitely many cases. The minimizing property is used only for (A1) and for stationarity. So the identity is tested on the whole domain, not on the optimal part.
* **The contradiction covers all pairs.** $\Delta K\equiv0$ gives $\{p_i\}=\{p_i'\}$. The coefficient of $\ln^2(\tau+p_i)$ is $\frac1{p_i-p_{i-1}}+\frac1{p_{i+1}-p_i}>0$. With equal sums this gives $\mathbf c=\mathbf c'$. So also reversed or permuted counts are excluded, and also different counts with the same number of bins.
* **Exceptional cases.** For fixed $n$: finitely many index pairs and compositions. Poisson: countably many $n$.
* **Common knots.** Knots at one place with different counts are stationary for both by Lemma 1. They stay inside a chain. The chain equations do not see where the observations lie.
* **Empty bins.** Heights do not increase to the right, by (2.3). So all bins before the last but one forced knot are occupied.
* **Bins that link the tail to the rest.** They belong to the blocks before the first decoupling one, or to $K_E$ and the interval $U$ that contains it. $U$ is bounded, so section 4.1 of the note does not use (S).
* **Norms.** $\sqrt{y_j}\le C\lambda^{1/3}\le C_fn^{1/3}$, and $\sum_ie^{-c\sqrt i/6}<\infty$.
* **Fixed $n$.** The bound is a function of data of probability at most $1-c$. Conditioning costs a constant factor. The event that a bin contains $K_E$ has probability $Cn^{-9}$ and costs a factor $C\sqrt n$.
* **Examples.** With $u=\ln x$: $\ln\tilde f=-u-a\ln u$ is convex in $x$, so $\tilde f$ is. $\int_1=\infty$ for $a>1$. The second example, with $\log\log$, is also right.
* **The table of limits there.** I recomputed $-0.00701$, $-0.00464$, $-0.00792$ from $K$.

## 4. The extension

### 4.1 Set-up

By assumption, for every $\epsilon>0$ there is $R$ such that on $[R,\infty)$ $f$ is analytic, $\psi$ is decreasing and convex, and
$$
0\le-x\psi'\le\epsilon\psi,\qquad 0\le x^2\psi''\le\epsilon\psi. \tag{H}
$$
I fix $\epsilon=10^{-16}$. Then $f''=\frac{\psi''}x-\frac{2\psi'}{x^2}+\frac{2\psi}{x^3}>0$ and $f'<0$. Put $g=-\psi'$. It is nonincreasing and $0\le g\le\epsilon f$.

For a bin $[a,b)$, $R<a<b$, with weight $\gamma=\frac cn>0$ let
$$
h=b-a,\quad H=\frac\gamma h,\quad E_l=H^2-2H\bar f+2Hf(a),\quad E_r=H^2-2H\bar f+2Hf(b),
$$
$$
D=f(a)-f(b),\qquad A=H-2\bar f+f(a)+f(b)=\frac{E_r}H+D=\frac{E_l+E_r}{2H}.
$$

**Shooting to the right.** Fix $a$ and $\gamma$. Then $\partial_bE_l=-\frac{2H}hA<0$, since $A\ge H$ by convexity. $E_l\to\infty$ as $b\downarrow a$, and $E_l\to0$ as $b\to\infty$. So for each $E>0$ there is exactly one $b>a$ with $E_l=E$. It is analytic in $(a,E)$, and so is $E_r$.

For $\mathbf c=(c_1,\dots,c_r)$ start with $(x_0,E_0)=(a,E)$. If $E_{j-1}>0$, bin $j$ gives $(x_j,E_j)$. Let $\mathcal D_{\mathbf c}$ be the set of all $(a,E)$ with $a>R$ and $E_0,\dots,E_{r-1}>0$. It is open. The right end $b_{\mathbf c}(a,E)=x_r$ is analytic on it.

**Minimizers are in the domain.** An occupied bin has $E_l=H^2+2H(f(a)-\bar f)>0$. So a stationary chain of a minimizer with occupied bins in $(R,\infty)$ has $(a,E(a+))\in\mathcal D_{\mathbf c}$.

### 4.2 The monotonicity lemma

> **Lemma M.** Let (H) hold with $\epsilon=10^{-16}$. Fix $a>R$ and the weights. If $E_0,\dots,E_m>0$, then
> $$\frac{\partial E_j}{\partial E}>0\ (0\le j\le m),\qquad\frac{\partial x_j}{\partial E}<0\ (1\le j\le m).$$

*Proof.* Let $\delta_j=-\partial x_j/\partial E$ and $\dot E_j=\partial E_j/\partial E$. So $\delta_0=0$, $\dot E_0=1$. Put
$$
J_j=x_j\dot E_j-2E_j\delta_j ,\qquad N_j=\sqrt{E_j}.
$$

**One bin.** Let the state be $(\delta,\dot E,J)$ at $a$, and $(\delta',\dot E',J')$ at $b$. Let $\bar g$ be the mean of $g$ on $[a,b]$, $\Gamma_1=g(a)-\bar g\ge0$, $\Gamma_2=\bar g-g(b)\ge0$. Then
$$
J'=J-2H(\Gamma_1\delta+\Gamma_2\delta'), \tag{4.1}
$$
$$
\delta'=\frac ba\,\delta\Bigl(1-\frac{h\Gamma_1}{bA}\Bigr)+\frac{Jh}{2HaA}. \tag{4.2}
$$

*Proof of (4.1).* The loss of the bin is $e(a,b)=\frac{\gamma^2}h-2\gamma\bar f$, with $\partial_ae=E_l$, $\partial_be=-E_r$. As $bf(b)-af(a)=-h\bar g$, scaling gives $aE_l-bE_r=-e+2\gamma\bar g$. Differentiate, with $de=E_l\,da-E_r\,db$. This gives $J-J'=2\gamma\,d\bar g$, and $h\,d\bar g=(g(b)-\bar g)\,db+(\bar g-g(a))\,da=\Gamma_2\delta'+\Gamma_1\delta$.

*Proof of (4.2).* $\partial_aE_l=\frac{2H}h\bigl(A-p\bigr)$ with $p=h|f'(a)|-D$. So $\delta'=\delta\frac{A-p}A+\frac{h\dot E}{2HA}$. Put $\dot E=\frac{J+2E_l\delta}a$ and $\frac{E_l}H=A+D$. The factor of $\frac\delta{aA}$ is $aA-ap+h(A+D)=bA+bD-ah|f'(a)|$. Now $a|f'(a)|=f(a)+g(a)$ and
$$
bD=hf(a)+\psi(a)-\psi(b)=hf(a)+h\bar g. \tag{4.3}
$$
So the factor is $bA-h\Gamma_1$.

**Simple facts,** for a bin with $E_l,E_r>0$, $\rho=\frac ba$, $N_l=\sqrt{E_l}$, $N_r=\sqrt{E_r}$:

* (a) $N_r\le H\le N_l$, since $f(b)\le\bar f\le f(a)$. So heights do not increase along the chain.
* (b) $A\ge D\ge\frac hbf(a)$, by (4.3).
* (c) $N_l-N_r=\frac{2HD}{N_l+N_r}\le2D$. So $N_j-2f(x_j)$ does not decrease along the chain.
* (d) $\psi(a)\le\rho^\epsilon\psi(b)$, $f(b)\le f(a)/\rho$, and $\bar f\le\psi(a)\frac{\ln\rho}h$.
* (e) $\Gamma_1,\Gamma_2\le g(a)-g(b)=\int_a^b\psi''\le\epsilon\psi(a)\frac h{ab}$. Also $\Gamma_1\le\epsilon f(a)$.
* (f) $\frac D{HA}=\frac{E_l-E_r}{H(E_l+E_r)}$.

If $J\ge0$ and $\delta\ge0$, not both zero, then (4.2), (b) and (e) give $\delta'>0$, since $\frac{h\Gamma_1}{bA}\le\epsilon$. For $\delta_j>0$ let $r_j=J_j/\delta_j$. Then
$$
\dot E_j=\frac{(r_j+2E_j)\,\delta_j}{x_j}. \tag{4.4}
$$
So it suffices to show $\delta_j>0$ and $r_j>-2E_j$ for $1\le j\le m$.

**The first bin.** From $\delta=0$, $\dot E=1$ one gets $\delta'=\frac h{2HA}$, $\dot E'=\frac1A\bigl(\frac{E_r}H+h|f'(b)|\bigr)$. So $r_1=\frac{2E_ra}h+2Hb|f'(b)|\ge2Hf(b)\ge f(x_1)N_1$.

**Phase 1.** Suppose $r\ge f(a)N_l$ at $a$, and $f(a)\ge\frac1{200}N_l$. Let $\rho_0=10^{10}$. I show that one of these holds at $b$:

* (P1) $r'\ge f(b)N_r$,
* (P2) $f(b)\le\frac1{200}N_r$ and $r'\ge-10^{-4}E_r$.

By (4.1) and (4.2)
$$
b\,r'=\frac{a(r-2H\Gamma_1)}{1-\frac{h\Gamma_1}{bA}+\frac{rh}{2HbA}}-2Hb\Gamma_2 . \tag{4.5}
$$
By (e) $r\ge2H\Gamma_1$. The right side increases in $r$. So put $r=f(a)N_l$. Let $K=1+\frac{f(a)N_lh}{2HbA}$. Then (P1) follows from
$$
\psi(a)N_l-2aH\Gamma_1\ \ge\ K\bigl(\psi(b)N_r+2Hb\Gamma_2\bigr). \tag{4.6}
$$

*Case $\rho\le\rho_0$.* By (b) and (f) $K\le1+\frac{N_lD}{2HA}=1+\frac{N_l(E_l-E_r)}{2H(E_l+E_r)}$. With $H\ge N_r$ and $\frac{1+t}{1+t^2}\le\frac{1+\sqrt2}2$
$$
N_l-KN_r\ge(N_l-N_r)\Bigl(1-\frac{N_l(N_l+N_r)}{2(E_l+E_r)}\Bigr)\ge0.39\,(N_l-N_r).
$$
By (c) $\frac{N_l-N_r}{N_l}\ge\frac{HD}{E_l}=\frac D{H+2(f(a)-\bar f)}\ge\frac D{200f(a)+2D}\ge\frac1{202}\cdot\frac hb$, with (b). Also $HK\le H+\frac12N_l\le\frac32N_l$. So by (e) the terms with $\Gamma$ in (4.6) are together at most $5\epsilon N_l\psi(a)\frac ha\le5\epsilon\rho_0^{1+\epsilon}N_l\psi(b)\frac hb$. As $\psi(a)\ge\psi(b)$, (4.6) follows from $\frac{0.39}{202}\ge5\epsilon\rho_0^{1+\epsilon}$. The left side is above $10^{-3}$, the right side below $10^{-5}$.

*Case $\rho>\rho_0$ and $N_r\le200\rho^{1/4}f(b)$.* From $E_r\ge H^2-2H\bar f$ one gets $H\le2\bar f+N_r$. So by (d)
$$
H\le f(a)\Bigl(\frac{4\ln\rho}\rho+200\rho^{-3/4}\Bigr)\le206\,\rho^{-3/4}f(a).
$$
As $\bar f\le\frac12f(a)$, $E_l\ge Hf(a)$. So $\frac H{N_l}\le\sqrt{H/f(a)}\le15\rho^{-3/8}$. By (b) $K\le1+\frac{N_l}{2H}$. Also $b\Gamma_2\le b\bar g=\frac bh(\psi(a)-\psi(b))$, $\frac bh=1+\frac1{\rho-1}\le2$ and $N_r\le H$. So the right side of (4.6) is at most
$$
\psi(b)\Bigl(H+\frac{N_l}2\Bigr)+4H\psi(a)+N_l\Bigl(1+\frac1{\rho-1}\Bigr)(\psi(a)-\psi(b)).
$$
The left side is at least $\psi(a)N_l-2\epsilon H\psi(a)$. The difference, divided by $N_l\psi(b)$, is at least
$$
\frac12-\rho^\epsilon\Bigl(\frac1{\rho-1}+6\cdot15\rho^{-3/8}\Bigr)>0 .
$$

*Case $\rho>\rho_0$ and $N_r>200\rho^{1/4}f(b)$.* The first term in (4.5) is not negative, so $r'\ge-2H\Gamma_2$. By (d)
$$
\Gamma_2\le\bar g\le\frac{\psi(a)}h\le2\rho^\epsilon f(b)\le\frac{\rho^{\epsilon-1/4}}{100}N_r\le10^{-4}\cdot\tfrac13N_r ,\qquad \bar f\le2\rho^\epsilon\ln\rho\,f(b)\le10^{-2}N_r .
$$
So $H\le2\bar f+N_r\le1.02N_r$ and $r'\ge-10^{-4}E_r$. This is (P2).

So as long as $f(x_j)\ge\frac1{200}N_j$, $r_j\ge f(x_j)N_j$ is passed on, or (P2) occurs. Let $x_*$ be the first knot $x_j$, $j\ge1$, with $f(x_*)\le\frac1{200}N_*$, if there is one. There $r_*\ge-10^{-4}E_*$. Before it $r_j>0$ and $\delta_j>0$. (If the starting point has $f(a)<\frac1{200}N_0$, then $x_*=x_1$, by (c), up to replacing $\frac1{200}$ by $\frac1{198}$. This changes nothing below.)

**Phase 2: from $x_*$ on.** Let $\epsilon_1=\frac1{198}$. So $f(x_*)\le\epsilon_1N_*$. By (c) and (a) $0.989N_*\le N_j\le N_*$ for all later $j$. So for later bins $H\ge0.989N_*$ and $A\ge E_r/H\ge0.97N_*$. Let $w_j=\max(0,-x_jr_j)$. So $w_*\le\epsilon_1N_*^2x_*$. I claim
$$
\delta_j>0,\qquad w_j\le5\epsilon_1N_*^2x_* . \tag{4.7}
$$
Suppose this holds up to the left end $a$ of a bin. By (4.2) $\delta'\ge\frac ba\delta\,d$ with $d=1-\frac{h\Gamma_1}{bA}-\frac{wh}{2HabA}$, and by (4.5)
$$
w'\le\frac{w+2Ha\Gamma_1}d+2Hb\Gamma_2 .
$$
*Sum of the additive terms.* With $\chi=xg\le\epsilon\psi$ we have $a\Gamma_1+b\Gamma_2=\chi(a)-\chi(b)+\psi(a)-\psi(b)\ge0$. This telescopes. As $H\le N_*$, the sum over all bins is at most $2N_*(1+\epsilon)\psi(x_*)\le2.1\epsilon_1N_*^2x_*$.
*Product of the $d$.* By (e) and (b) $\sum\frac{h\Gamma_1}{bA}\le\epsilon\sum\frac{D}{0.97N_*}\le2\epsilon\epsilon_1$. By (4.7) and $\frac h{ab}=\frac1a-\frac1b$ $\sum\frac{wh}{2HabA}\le\frac{5\epsilon_1N_*^2x_*}{1.9N_*^2x_*}\le2.7\epsilon_1$. So $\prod d\ge1-3\epsilon_1\ge0.98$, and every $d>0$.
So $w'\le\frac{1+2.1}{0.98}\epsilon_1N_*^2x_*<5\epsilon_1N_*^2x_*$, and $\delta'>0$. This proves (4.7) by induction.
Then $|r_j|\le5\epsilon_1N_*^2<E_j$ whenever $r_j<0$. By (4.4) $\dot E_j>0$. $\blacksquare$

**The lemma is false for general convex decreasing $f$.** For $f=1+5(2-x)_+$ there are chains of two bins with $E_1,E_2>0$ and $\partial E_2/\partial E<0$. (Computed, with exact formulas for the derivative: $x=0.748,\,1.300,\,4.247$, $E_1=6.438$, $E_2=0.0723$, $\partial E_2/\partial E=-0.0128$.) So something like (H) is needed.

### 4.3 The common domain is connected

Let $\mathbf c,\mathbf c'$ have the same sum, and $\mathcal D=\mathcal D_{\mathbf c}\cap\mathcal D_{\mathbf c'}$.

*Rays.* If $(a,E)\in\mathcal D_{\mathbf c}$ and $E'>E$, then $(a,E')\in\mathcal D_{\mathbf c}$. Let $E^*$ be the supremum of the $E'$ such that $\{a\}\times[E,E']\subset\mathcal D_{\mathbf c}$. Suppose $E^*<\infty$. By Lemma M, as $E'\uparrow E^*$, each $E_j$, $j\le r-1$, increases and each $x_j$, $1\le j\le r-1$, decreases. Bins have $h\ge\gamma/\sqrt{E^*}$, by (a) with $E_j\le E_0$. So the knots converge to a chain that starts at $(a,E^*)$ and has $E_0,\dots,E_{r-1}>0$. So $(a,E^*)\in\mathcal D_{\mathbf c}$. This set is open, a contradiction.

*Sections are not empty.* For fixed $a$ and $E\to\infty$ the chain shrinks to $a$ and all its energies are large.

*Paths.* Let $(a_1,E_1),(a_2,E_2)\in\mathcal D$. Each $\alpha\in[a_1,a_2]$ has a neighbourhood $I_\alpha$ and a number $e_\alpha$ with $I_\alpha\times[e_\alpha,\infty)\subset\mathcal D$, since $\mathcal D$ is open and consists of rays. Finitely many $I_\alpha$ cover $[a_1,a_2]$. So $[a_1,a_2]\times\{e\}\subset\mathcal D$ for some $e\ge E_1,E_2$. Go up, across and down. $\square$

### 4.4 Different counts give different functions

Suppose $\mathbf c\ne\mathbf c'$ and $b_{\mathbf c}\equiv b_{\mathbf c'}$ on $\mathcal D$. Fix $0<l_1<l_2<r$. For large $s$ consider chains on $[sl,sr]$, $l_1\le l\le l_2$. Put $y=\psi(s)\to0$ and $\varphi_s(u)=f(su)/f(s)$. By (H) for every $\epsilon$, $\varphi_s\to\frac1u$ in $C^1$, locally uniformly on $(0,\infty)$. ($\psi\to0$, since $f$ is integrable.)

*Critical chains.* Let $S=\sum\gamma_i$, $t_i=l+(r-l)p_i$. The scaled loss is
$$
sL=\sum\frac{\gamma_i^2}{h_i}-2y\sum\gamma_i\bar\varphi_i .
$$
Near $(t_i)$ it is strictly convex in the knots for small $y$. So there is one critical chain there, and it is the minimum over a fixed neighbourhood. All its scaled energies are close to $S^2/(r-l)^2$, so they are positive, and the chain is in $\mathcal D_{\mathbf c}$. As in Step 3 there,
$$
sL_{\mathbf c}(l,r)=\frac{(S-y\int_l^r\varphi_s)^2}{r-l}-y^2\bigl(K_{\mathbf c}(l,r)+o(1)\bigr),\qquad K_{\mathbf c}=\sum_i\frac{\ln^2(t_i/t_{i-1})}{t_i-t_{i-1}} .
$$
(Lower bound: Cauchy and Schwarz. Upper bound: the knots with $H_i-y\bar\varphi_i$ constant, which are $O(y)$ from $t_i$.)

*Equal left energies.* Let $E,E'$ be the left energies of the two critical chains on $[sl,sr]$. Then $b_{\mathbf c}(sl,E)=sr=b_{\mathbf c'}(sl,E')=b_{\mathbf c}(sl,E')$. ($(sl,E')\in\mathcal D$ for large $s$: also the chain $\mathbf c$ with this start is close to a noise chain.) On the ray between them $E_r>0$, so by Lemma M $b_{\mathbf c}(sl,\cdot)$ is strictly decreasing. So $E=E'$.

*End.* $\partial_lL$ is the left energy. So $L_{\mathbf c}-L_{\mathbf c'}$ does not depend on $l\in[l_1,l_2]$. Divide by $y^2$ and let $s\to\infty$: $\Delta K(l_1,r)=\Delta K(l_2,r)$. As $0\le K_{\mathbf c}(l_2,r)\le(r-l_2)/l_2^2$, $l_2\uparrow r$ gives $\Delta K\equiv0$. By the last part of Step 3 there (logarithmic singularities at $\tau=-p_i$) $\mathbf c=\mathbf c'$, a contradiction. $\square$

### 4.5 Proof of Theorem B

Choose $K_E$ beyond $R$. Let $P,Q$ be minimizers with common knots at observations $a<b$ in the outer part and occupied bins between. Cut at all common knots at observations. On one part all inner knots are stationary, by Lemma 1. By (A1) $E_P(a+)=E_Q(a+)=:E$. So $(a,E)\in\mathcal D$ and $b=b_{\mathbf c}(a,E)=b_{\mathbf c'}(a,E)$, where $\mathbf c,\mathbf c'$ have the same sum.
If $\mathbf c\ne\mathbf c'$, then $b_{\mathbf c}-b_{\mathbf c'}$ is analytic and not identically zero on the connected set $\mathcal D$. Its zero set $Z$ is a null set. $(a,b)$ lies in the image of $Z$ under the $C^1$ map $(a,E)\mapsto(a,b_{\mathbf c}(a,E))$, which is a null set. Two order statistics have a joint density. There are finitely many cases for fixed $n$. So almost surely $\mathbf c=\mathbf c'$ on every part. A chain is determined by $a$, $E$ and its counts. So $P=Q$ on $[a,b]$.
Step 5 there, with finding 5, gives the bound $C_fn^{1/3}$ in both models. It uses only that $f$ decreases on the end. $\blacksquare$

### 4.6 Corollary C: tame densities

Let $f$ be bounded and tame, with an infinite end that fails (S). By section 1 of the note and [normal-limit.md](../notes/normal-limit.md), $xf'/f\to-1$. I check the hypotheses of Theorem B, except analyticity.

* $\psi=xf$ is definable, positive and tends to $0$. So it is strictly decreasing near infinity. $\psi''$ has one sign there. It is not negative, since a decreasing concave function is not bounded below. So $\psi$ is convex.
* $u=-x\psi'/\psi=-1-xf'/f\to0$.
* $xu'$ has a limit. If it were not $0$, $u$ would grow like $\ln x$. So $xu'\to0$, and $x^2\psi''/\psi=u^2+u-xu'\to0$.

*Analyticity.* In the standard structure, the Pfaffian closure of $\mathbb R_{an,\exp}$, a definable function of one variable is analytic off finitely many points. This rests on two quoted facts.

* $\mathbb R_{an,\exp}$ has analytic cell decomposition (van den Dries and Miller 1994, quoted from memory).
* If $\mathcal R$ has analytic cell decomposition, then every set definable in its Pfaffian closure is a projection of a nested pfaffian set, and each such projection is a finite union of projections of analytic manifolds $Y$, on each of which some choice of coordinates is an immersion ([Lion and Speissegger](https://arxiv.org/abs/math/0602196), Main Theorem, Corollary 1 and statement (P3). I read these statements, not their proofs).

Apply the second fact to the graph of $f$, after a bounded change of coordinates. The graph contains no open set, so $\dim Y\le1$. If $x$ is a coordinate on $Y$, $f$ is locally analytic. If $y$ is one, $x$ is locally an analytic function of $y$, and $f$ is analytic except at critical values. These form a definable null set, so they are finitely many. $\square$

Now take the proof of Theorem 1 of the note. (S) is used only in section 4.2, for the sum in (4.1). For an end that fails (S), use Theorem B instead. So the claim of section 4 there holds, with $\|Z_n\|_2=o(\sqrt n)$, and with it Theorem 1 and the corollary on visible bins. $\blacksquare$

### 4.7 What is missing for all o-minimal structures

There are o-minimal structures with definable functions that are analytic on no neighbourhood of infinity (from memory, not looked up). Lemma M and section 4.3 hold for them too. They use only two derivatives. Section 4.4 also holds: $b_{\mathbf c}\not\equiv b_{\mathbf c'}$.

**Only one thing is missing: that the zero set of $b_{\mathbf c}-b_{\mathbf c'}$ is a null set.** Without analyticity it may contain an open set. The set is definable for each pair $(\mathbf c,\mathbf c')$, but it may depend on $\mathbf c,\mathbf c'$ and $n$ in a way I cannot control for all of them at once.

* Quasianalytic smooth tails would do, if the class is closed under integration and implicit functions. I only expect this.
* Compactness with the limit $\frac1u$ controls a bounded number of bins, ends $a,b$ with bounded ratio, and $\lambda=nxf$ in a compact set. This is not enough. The shells with $\lambda\le\eta$ hold about $\eta^{1-1/a}n^{1/a}$ observations, which is more than $\sqrt n$ for $1<a<2$.

For analytic regular ends that are not tame, for example with oscillating $xf'/f$, the proof of section 4.4 needs a limit of $f(su)/f(s)$, and Lemma M needs (H). I have no proof for them.

## 5. Attempts to break it

* **Identities (4.1) and (4.2).** Compared with central differences of the exact bin map for $f=1/(x\log^Ax)$, 60 random bins, $10\le a\le10^{40}$, $b/a$ up to $10^6$, 60 digits. Largest relative error $2\cdot10^{-31}$.
* **Lemma M far outside its hypotheses.** Chains of up to 7 bins, $b/a$ up to $10^8$ in one bin, right energies pushed down to $10^{-12}E_l$. For $f=1/(x\log^Ax)$, $1.05\le A\le5$, starting between $1.01$ and $10^{60}$: 16860 bins, no failure. For $f=x^{-\theta}$, $\theta=1.2,2,3$: 12222 bins, no failure. So the constant $10^{-16}$ comes from the proof, not from the problem. **[Correction, added later: this conclusion is wrong. The [next referee](count-gap-tame-referee.md), finding 1, has chains for $f=x^{-2}$ and $1/(x\log^5x)$ where Lemma M fails. Some smallness of $\epsilon$ is needed. The proofs are not affected.]** But the kinked $f$ in section 4.2 does fail (2231 of 552336 bins).
* **Small $n$, exact ties.** Take $f=1/(x\log^2x)$ on $[e,\infty)$ and common knots $a,b$ at observations. A composition that refines another one by one cut has strictly smaller least loss, by (2.2): cut where $W$ meets its chord. So the first candidates have four observations. I looked for ties between the least losses as $b$ varies, $a=10$ and $1000$, $\lambda=1$ and $5$, for three pairs. $\lambda=nxf$ at $a$, energies in units $(an)^{-2}$:

| $a$ | $\lambda$ | Counts | Tie at $b/a$ | Energies at $a$ |
|---:|---:|---|---:|---|
| 10 | 1 | $(1,3)$ and $(2,1,1)$ | 2.1136 | 16.619, 16.606 |
| 1000 | 1 | $(1,3)$ and $(2,1,1)$ | 2.7687 | 7.548, 7.535 |
| 1000 | 5 | $(3,1)$ and $(1,1,2)$ | 9.4299 | 15.721, 14.492 |

  So ties of the losses do occur, at isolated $b$. This is what the proof predicts: probability zero. In all three the energies differ, so by (A1) not both partitions can be minimizers at a typical sample. The search was a coarse grid, and it did not check that these chains fit a real sample. I found no counterexample.

## 6. What I could not check

* The quoted lemmas of [T] and [V], in particular [T, Lemma 6] and [V, Lemmas 1 and 5]. I read [T, sections 2 to 5] and the proof of [V, Lemma 5] only to see that they are used correctly.
* The proofs of the two quoted facts on analyticity in section 4.6.
* Sections 4.1 and 4.3 of count-gap.md beyond their use of (S), and section 3 of the first report (linear densities).
* Lemma M has explicit constants. I checked each inequality by hand. Nobody else has. **It is the step to referee first.**

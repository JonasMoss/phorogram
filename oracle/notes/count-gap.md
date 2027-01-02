# The gap between the greatest and the least number of bins

*By an AI agent. Written proof. For densities of the class `Shape`, tails and poles included, Theorem 1 is now in Lean by another proof: [gap-lean.md](gap-lean.md). Theorem 2, the corollary on visible bins and Proposition 3 are not in Lean. For positive $C^2$ densities on $[0,1]$ there is a shorter proof with stronger results, and it is in Lean: [gap-smooth.md](gap-smooth.md). [Refereed](../reviews/count-gap-referee.md) by a second agent: correct after small repairs. The repairs are made here, and the referee has not reread them. The corollary on visible bins and Proposition 3 were added later and [checked](../reviews/free-cuts-referee.md) by another agent: correct.* Lemmas 1 and 2 are proved here in full. Section 4 uses results of the notes below.

Continues [normal-limit.md](normal-limit.md) = [NL]. Also used: [variance-all.md](variance-all.md) = [A], [variance-tails.md](variance-tails.md) = [T], [variance-general.md](variance-general.md) = [V].

## 1. Result

$m^-\le m^+$ are the least and the greatest number of occupied bins of minimizers of $\int(H-f)^2$. $S_1,\dots,S_K$ are the maximal intervals on which $f$ is constant and positive, $p_k=P(S_k)$. $R_k$ are independent standard Rayleigh variables. $\|\cdot\|_2$ is the $L^2$ norm.

**Condition (S).** $\int_E\sqrt{|f'(x)|}\,dx<\infty$ for every regular infinite end $E$.

> **Theorem 1.** Let $f$ be as in Theorem 2 of [NL], and let (S) hold. Then, for fixed $n$ and in the Poisson model,
> $$\frac{m^+-m^-}{\sqrt n}\Rightarrow\sum_{k=1}^K\sqrt{p_k}\,R_k ,$$
> and first and second moments converge. In particular
> $$\mathbb Em^+-\mathbb Em^-=\sqrt{\frac{\pi n}2}\,\sum_k\sqrt{p_k}+o(\sqrt n).$$
> If $f$ is constant on no interval, then $\|m^+-m^-\|_2=o(\sqrt n)$.

The convergence is joint with $(m^--\mathbb Em^-)/\sqrt n\Rightarrow\sigma G$, with $G$ independent of the $R_k$.

**On (S).** It concerns only extremely heavy tails.

* It holds if $\mathbb E\log^p(1+|X|)<\infty$ for some $p>1$. So any moment of positive order is enough. On light ends nothing is asked.
* For a tail $1/(x\log^ax)$ it holds exactly for $a>2$. But for tails proportional to $1/(x\log^ax)$ the theorem is true without (S), for every $a>1$. The proof is in the [report](../reviews/count-gap-referee.md), section 2, and a [third agent](../reviews/count-gap-heavy-tails.md) checked it: correct after small repairs.
* **For tame densities (S) is not needed**, if "tame" is meant in the standard sense of [NL]: definable in the Pfaffian closure of the real field with $\exp$ and all analytic functions on compact boxes. More generally it is enough that $f$ is tame, and real analytic near each infinite end that fails (S). The proof is in section 4 of the [second report](../reviews/count-gap-heavy-tails.md), and it was [refereed](../reviews/count-gap-tame-referee.md) by a fourth agent: correct. *Unbounded $f$:* the proof is in section 5 of [this report](../reviews/unbounded-densities-referee.md), and it was [refereed](../reviews/unbounded-gap-referee.md) by another agent: correct.

> **Theorem 1 for tame densities.** Theorem 1 and the corollary on visible bins hold for every density that is tame in the standard sense, with no condition on tails or poles.


*Proof of the first item.* Let $P_i=P(2^i\le|X|<2^{i+1})$ at the end. There $|f'|=\theta f/|x|$ with $a\le\theta\le b$, and $f$ varies by a bounded factor on each shell. So (S) is the same as $\sum\sqrt{P_i}<\infty$. By Cauchy and Schwarz $\sum\sqrt{P_i}\le(\sum i^pP_i)^{1/2}(\sum i^{-p})^{1/2}$. $\square$

> **Theorem 2 (uniqueness).** Let $f$ be a density on $[0,1]$ that is strictly monotone, and convex or concave. Let $f\ge c>0$ and $c\le|f'|\le1/c$ almost everywhere. Let the bins partition $[0,1]$. Then for fixed $n$ the minimizer is unique with probability at least $1-C_fn^{-8}$. On this event $m^+=m^-$.

> **Corollary (visible bins).** For a minimizer $H$ let $m^{\rm vis}(H)$ be the number of maximal intervals on which $H$ is constant and positive. This is the number of bins that a plot of $H$ shows. Under the assumptions of Theorem 1
> $$m^-\le m^{\rm vis}(H)\ \text{ for every }H,\qquad\Bigl\|\sup_H\bigl(m^{\rm vis}(H)-m^-\bigr)\Bigr\|_2=o(\sqrt n),\qquad\frac{m^{\rm vis}(H)-\mathbb Em^-}{\sqrt n}\Rightarrow\sigma G$$
> for every choice of $H$ among the minimizers. So the Rayleigh terms count edges between bins of equal height, and nothing else. The proof is at the end of [section 4.3](#43-end-of-the-proof).

**Exact equality fails in general.** It is false that $m^+=m^-$ almost surely for every $f$ that is constant on no interval.

> **Example.** Let $f(x)=1+\epsilon\cos2\pi x$ on $[0,1]$ with small $\epsilon>0$, $n=2$, bins that partition $[0,1]$. If each half holds one observation, which has probability $\frac12$, then $m^-=1$ and $m^+=2$.

*Proof.* For adjacent bins of a minimizer (2.3) below gives $|\Delta H|\le2\operatorname{osc}f=4\epsilon$. There are at most $5$ bins and $\int H=1$, so $|H-1|\le C\epsilon$. So for small $\epsilon$ no bin is empty. The candidates are one bin, and $\{0,t,1\}$ with one observation on each side of $t$. By (2.2) the second costs more than the first by $\frac{1}{t(1-t)}(d^2-g^2)$ with $d=\frac12-F(t)$, $g=t-F(t)$. Here $F(t)=t+\frac\epsilon{2\pi}\sin2\pi t$. So $d^2-g^2=(\frac12-t)(d+g)$, where $|g|\le\epsilon|\frac12-t|$ and $d$ is between $(1-\epsilon)(\frac12-t)$ and $(1+\epsilon)(\frac12-t)$. Hence $d^2-g^2\ge(1-2\epsilon)(\frac12-t)^2$. This is positive for $t\ne\frac12$, and at $t=\frac12$ the two losses are equal. $\square$

Here the free knot is a contact in a bin on which $f$ is not monotone. Such bins cost at most $o(\sqrt n)$ in Theorem 1.

The example is one case of this.

> **Proposition 3 (ties without flat pieces).** Let $\psi$ be Lipschitz on $[0,1]$ with $\psi(0)=\psi(1)=0$, and let $\psi(\frac jn)=0$ for some $0<j<n$. Then for small $\kappa>0$, depending on $\psi$ and $n$, the density $f=1+\kappa\psi'$ has $m^-=1$ and $m^+=2$ with positive probability.

* *Symmetry.* If $f$ is symmetric about $\frac12$, then $\psi(\frac12)=0$. So every even $n$ has ties: for a symmetric triangle, a symmetric quadratic and a cosine alike, if they are close enough to uniform. (How close depends on $n$.)
* *Without symmetry.* For the quadratic density with $\psi(x)=x(x-1)(x-r)$, $r=\frac jq$ rational, every multiple $n$ of $q$ has ties for small $\kappa$. If $r$ is irrational, this kind of tie does not occur.

*Proof.* Let $L\ge1$ be the Lipschitz constant. Let the first $j$ observations lie in $(0,\frac1{2n})$ and the others in $(1-\frac1{2n},1)$. This has positive probability. At a knot $t$ with count $c$ let $e=\frac cn-t$. For a partition let $\Delta e$, $\Delta\psi$ be the increments over a bin of length $h$. Then $H-1=\Delta e/h$, and the loss minus the loss of the single bin is
$$
D=\sum\frac{\Delta e\,(\Delta e-2\kappa\Delta\psi)}h .
$$
Let $D\le0$. Then $\|H-1\|_2\le2\kappa L$, so $|e|\le2\kappa L$ at all knots. For small $\kappa$ this leaves only the counts $0,j,n$, at places within $2\kappa L$ of $0,\frac jn,1$: another count $c$ occurs only at $t<\frac1{2n}$ or $t>1-\frac1{2n}$, where $|e|\ge\frac1{2n}$, and so does $j$ at such places. An empty bin has $\Delta e=-h$ and $|\Delta\psi|\le Lh$. So its term is at least $\frac12(\Delta e)^2/h$. An occupied bin has $h\ge\frac1{2n}$. As $\psi=0$ at $0,\frac jn,1$, there $|\psi|\le L|e|$ at both ends, and the term is at least $(\Delta e)^2/h-16n\kappa L\max e^2$. There are at most two occupied bins. So
$$
D\ge\tfrac12\int(H-1)^2-32n\kappa L\max e^2\ge\bigl(\tfrac12-32n\kappa L\bigr)\max e^2 ,
$$
since $e$ is a primitive of $H-1$, up to sign, at the knots. For small $\kappa$ this is positive unless $e=0$ at all knots. So the minimizers are the single bin and $\{0,\frac jn,1\}$, and no others. $\square$

**More.** [free-cuts.md](free-cuts.md) treats all densities close to uniform and the Beta family.

**What can tie.** By Lemma 1 all minimizers share their knots with nonzero force. In Proposition 3 all knots inside $(0,1)$ are stationary. Their places depend on the counts only, not on the sample, and this is why a tie can have positive probability. For non-constant analytic pieces I expect that ties need this, since a knot at an observation would have to satisfy an equation that has probability zero. Such partitions, with no knot at an observation, should be very rare for large $n$. Neither statement is proved here. Theorem 2 covers monotone convex or concave densities that are bounded away from $0$, with $|f'|$ bounded away from $0$ and $\infty$.

**Key idea.** Move one observation. The derivative of the least loss is the force on the knot at this observation. So almost surely all minimizers have the same knots with nonzero force (Lemma 1). Between two such knots every knot is stationary. Then the slopes are nearly rigid: two different stationary solutions would differ by at most $72\,\frac{\operatorname{osc}f}{\inf f}$ times their own difference (Lemma 2). So they are equal where $f$ varies little, and this is the case between neighbouring forced knots.

## 2. Two facts

**Conventions.** Partitions are those of [V, section 2]: a knot at an observation may use the left or the right count. $F_n$ is the empirical distribution function, $W=F_n-F$ (not multiplied by $n$ here). A *knot* is a pair of a place $t$ and a count, so $F_n(t)$ and $W(t)$ are defined at it. Two minimizers have a *common* knot if place and count agree. For a bin $B$ of length $h$ with $c$ observations
$$
H=\frac c{nh},\quad \bar f=\frac{P(B)}h,\quad\zeta=H-\bar f,\qquad\text{loss of }B\text{ (without }\textstyle\int f^2)=h(H^2-2H\bar f).
$$

*Force.* On $B$ put $E(x)=H^2-2H\bar f+2Hf(x)$. Let $f$ be continuous at the knot $t$, and let $B_1,B_2$ be the bins on its two sides. If $t$ moves and the counts stay, the derivative of the loss in $t$ is
$$
E_{B_2}(t)-E_{B_1}(t)=:\text{ force at }t. \tag{2.1}
$$
(Differentiate $\frac{c^2}{n^2h}-\frac{2c}{nh}P(B)$.) A knot is *stationary* if its force is zero. In a minimizer every knot inside a gap between observations is stationary.

*Split and merge.* Cut $B=[l,r)$ at $t$ into parts with lengths $h_1,h_2$ and means $\bar f_1,\bar f_2$ of $f$. The loss changes by
$$
\frac h{h_1h_2}\bigl(d^2-g^2\bigr),\qquad g=\int_l^t(\bar f_B-f)=\frac{h_1h_2}h(\bar f_2-\bar f_1),\tag{2.2}
$$
where $d$ is $W(t)$ minus the chord of $W$ over $[l,r]$. (Split identity, [T, (2.6)].) So if $B_1,B_2$ are adjacent bins of a minimizer and $\delta=\bar f_2-\bar f_1$, then $(\zeta_2-\zeta_1)^2\le\delta^2$, that is
$$
0\le H_2-H_1\le2\delta\quad(\delta\ge0),\qquad 2\delta\le H_2-H_1\le0\quad(\delta\le0). \tag{2.3}
$$

**Lemma 1 (common knots).** Let $f$ be a bounded density and $O$ an open set on which $f$ is continuous. Almost surely the following holds for all minimizers $P,Q$: every knot of $P$ in $O$ with nonzero force is a knot of $Q$, with the same count.

*Proof.* It suffices to treat fixed $n$. Let $V(x)$ be the least loss for the ordered sample $x=(x_1<\dots<x_n)$.

*$V$ is locally Lipschitz.* Let $x'$ be close to $x$. Let $\varphi$ be the piecewise linear map with $\varphi(x_i')=x_i$ that is the identity outside a neighbourhood of the sample, and fixes the ends of the interval. Its slopes are $1+O(|x-x'|)$. Move the knots of a minimizer for $x'$ by $\varphi$. The counts stay. As $P(B)\le h\sup f$, an occupied bin contributes at least $\frac{c^2}{n^2h}-C$. So the occupied bins of minimizers have lengths bounded below, locally uniformly in $x$. So the loss changes by $O(|x-x'|)$. Hence $V(x)\le V(x')+C|x-x'|$, and the roles can be exchanged.

*Derivatives.* By Rademacher's theorem $V$ is differentiable at almost every $x$. The sample has a density, so almost surely it is such a point. Let $P$ be a minimizer with a knot at $x_i\in O$ with force $\phi$. Move $x_i$ and this knot together by $\epsilon$. The loss becomes $V(x)+\epsilon\phi+o(\epsilon)$ for both signs of $\epsilon$, and it is at least $V(x+\epsilon e_i)$. So $\partial_iV(x)=\phi$. If a minimizer $Q$ has no knot at $x_i$, the same argument without moving a knot gives $\partial_iV(x)=0$. So if $\phi\ne0$, every minimizer has a knot at $x_i$ with force $\phi$.

*Counts.* If the knot has the left count, it can move to the left while the observations stay. So $\phi\le0$. With the right count $\phi\ge0$. So the counts agree. Knots of $P$ that are not at an observation are stationary. $\square$

**Lemma 2 (rigidity).** Let $J=[a,b]$. Let $f$ be continuous and strictly monotone on $J$, and convex or concave there, with $\mathfrak m=\inf_Jf>0$ and
$$
\operatorname{osc}_Jf<\frac{\mathfrak m}{72}.
$$
Let $P,Q$ be minimizers for the same sample with common knots at $a$ and at $b$. Suppose that all their knots in $(a,b)$ are stationary, and that all their bins in $J$ have height at least $\frac12\mathfrak m$. Then $P=Q$ on $J$.

*Proof.* By reflection let $f$ be increasing. Write $o=\operatorname{osc}_Jf$, $\theta=|J|$. Then $f$ is absolutely continuous on $J$ and $f'\ge0$ is monotone. If $J$ is one bin for both, there is nothing to prove. For $x\in J$ let $\bar f_P(x),H_P(x),\zeta_P(x),E_P(x)$ belong to the bin $B$ of $P$ that contains $x$. Let $\omega_P$ be the polygon through the points $(t,W(t))$, $t$ the knots of $P$. So $\omega_P'=\zeta_P$. The same for $Q$. Put
$$
\rho=\omega_P-\omega_Q,\qquad c=\sup_J|\rho|,\qquad\Delta=\bar f_P-\bar f_Q,\qquad\psi=E_P-E_Q .
$$
$\rho(a)=\rho(b)=0$. I show $c=0$.

*Step 1: an equation for $\rho'$.* $(\zeta+f)^2=(H-\bar f+f)^2=E+(f-\bar f)^2$ in every bin. Subtract:
$$
\rho'=w\,(\psi+\beta),\qquad\beta=(f-\bar f_P)^2-(f-\bar f_Q)^2,\qquad w=\frac1{2f+\zeta_P+\zeta_Q}. \tag{2.4}
$$
Here $\frac1w=H_P+H_Q+2f-\bar f_P-\bar f_Q\ge\mathfrak m-2o>\frac12\mathfrak m$. By (2.3) $H_P$ varies on $J$ by at most $2o$, and so does $H_Q$. So $\frac1w$ varies by at most $8o\le\frac19\mathfrak m$. Hence $0<w\le\frac2{\mathfrak m}$ and $\sup w\le2\inf w$.
All knots in $(a,b)$ are stationary. So by (2.1) $E_P$ and $E_Q$ are continuous on $J$. In every bin $dE=2H\,df$. With $A_P=\int H_P$, normalized by $A_P(a)=F_n(a)$, and $D=A_P-A_Q$,
$$
\psi(x)-\psi(y)=2\int_y^xf'\,dD. \tag{2.5}
$$

*Step 2: cells.* For a bin $B=[l,r)$ let $G_B(x)=\int_l^x(\bar f_B-f)\ge0$. Let $t$ be a knot of $Q$ inside a bin $B$ of $P$. Then $\omega_Q(t)=W(t)$, and $\omega_P$ is the chord of $W$ over $B$. (If $P$ and $Q$ have a knot at the same place with different counts, this place is an end of a bin for both, and $G_P=G_Q=0$ there.) $P$ is a minimizer. So (2.2) gives
$$
G_B(t)\le|\rho(t)|\le c. \tag{2.6}
$$
The same holds with $P$ and $Q$ exchanged. The common refinement cuts $J$ into *cells* $I=B_P\cap B_Q$. Let $G_P(x)=G_{B_P}(x)$, and $G_Q$ likewise. At the ends of a cell both are between $0$ and $c$, by (2.6), as they vanish at the ends of their own bins. On $I$
$$
G_P-G_Q\ \text{ is affine with slope }\Delta .
$$
So $|G_P-G_Q|\le c$ on $J$, and $|I|\,|\Delta|\le2c$ on each cell.
In a bin the curve $A$ is $F$ plus the chord of $W$ plus $G$. So $D=\rho+G_P-G_Q$ and
$$
|D|\le2c. \tag{2.7}
$$

*Step 3: $\int_J|\beta|\le16\,c\,o$.* Let $a_P=|\bar f_I-\bar f_P|$ and $a_Q=|\bar f_I-\bar f_Q|$ on the cell $I$. First, for each bin $B$ of $P$
$$
\sum_{I\subset B}|I|\,a_P\le3c. \tag{2.8}
$$
Indeed let $f(z)=\bar f_B$. The cells left of $z$ form an interval $[l,t^*]$, and they contribute $\int_l^{t^*}(\bar f_B-f)=G_B(t^*)\le c$. The cells right of $z$ contribute at most $c$ in the same way. The cell $[s,e]$ that contains $z$ inside contributes $|G_B(e)-G_B(s)|\le c$. Now $\beta=-\Delta\,(2f-\bar f_P-\bar f_Q)$, $|\Delta|\le a_P+a_Q$ and $|I||\Delta|\le2c$. So
$$
\int_I|\beta|\le|I||\Delta|\bigl(2\operatorname{osc}_If+a_P+a_Q\bigr)\le4c\operatorname{osc}_If+2|I|a_P^2+2|I|a_Q^2 .
$$
On $B$ we have $a_P\le\operatorname{osc}_Bf$. So $\sum_I|I|a_P^2\le3c\sum_B\operatorname{osc}_Bf\le3c\,o$ by (2.8), and the same for $Q$. The sum is at most $4co+6co+6co$.

*Step 4: $\psi$.* Let $f'$ be nondecreasing. (If it is nonincreasing, use $b$ in place of $a$.) $D(a)=0$. Integrate (2.5) by parts and use (2.7):
$$
|\psi(x)-\psi(a)|\le2\Bigl(2cf'(x)+2c\bigl(f'(x)-f'(a)\bigr)\Bigr)\le8c\,f'(x),\qquad\int_J|\psi-\psi(a)|\le8c\,o .
$$
By (2.4) and $\int_J\rho'=0$, $\psi(a)\int_Jw=-\int_Jw(\beta+\psi-\psi(a))$. So $\theta|\psi(a)|\le2(16+8)co=48co$, and $\int_J|\psi|\le56\,co$.

*Step 5: end.* As $\rho$ vanishes at $a$ and $b$,
$$
2c\le\int_J|\rho'|\le\frac2{\mathfrak m}(56+16)\,c\,o,\qquad\text{that is}\qquad c\le\frac{72\,o}{\mathfrak m}\,c .
$$
So $c=0$. Then (2.6) gives $G_B(t)=0$ for a knot $t$ of $Q$ inside a bin $B$ of $P$. But $G_B>0$ inside $B$, because $f$ is strictly monotone. So there is no such knot, and none with $P$ and $Q$ exchanged. The knots have the same places, and since $\rho=0$ also the same counts. $\square$

*Remarks.* The lemma does not use $n$. A contact inside a bin gives a second minimizer, with one more knot. So Lemmas 1 and 2 together also exclude contacts. Convexity is used only in step 4.

**Lemma 3 (use).** Let $f$ be convex or concave and strictly monotone on $J^*=[a,b]$, and continuous there, with $(a,b)\subset O$, with $\operatorname{osc}_{J^*}f<\frac1{80}\inf_{J^*}f$ and $F_n(b)-F_n(a)\ge\frac34P(J^*)$. Almost surely any two minimizers with common knots at $a$ and $b$ agree on $J^*$.

*Proof.* Let $\mathfrak m^*=\inf_{J^*}f$. The mean of $H_P$ over $J^*$ is at least $\frac34\mathfrak m^*$. So some bin in $J^*$ has at least this height. By (2.3) heights differ by at most $2\operatorname{osc}_{J^*}f\le\frac1{40}\mathfrak m^*$. So all heights are at least $0.72\,\mathfrak m^*$. Cut $J^*$ at all common knots with nonzero force. By Lemma 1 all other knots in $J^*$ are stationary, for $P$ and for $Q$. On each part $J$, $\mathfrak m\le\frac{81}{80}\mathfrak m^*$, so all heights are at least $\frac12\mathfrak m$. Lemma 2 applies to $J$. $\square$

So it remains to find common knots that are close to each other. The forced knots of [A] and [T] are such.

## 3. Proof of Theorem 2

Notation of [A]. By reflection $k=|f'|$ is nondecreasing on $U=(0,1)$. All units $\ell(y)$ are of order $n^{-1/3}$ and all $N(y)$ of order $n^{2/3}$. $k$ doubles at most $C_f$ times. So the greedy rule of [A, section 6] fills $[y_0,1-w_n]$, $y_0\le C_fn^{-1/3}$, with tame blocks and at most $C_f$ steps. Let $u_0=\lceil\log^9n\rceil$. By [A, Lemma 4] every $u_0$ consecutive tame blocks contain one with the event $S_I$, off an event of probability $n(Ce^{-c\log^{9/8}n}+Cn^{-20})$. By [A, Lemma 3] such a block contains a knot of every minimizer, with its count, off $\Xi$, $\Pr(\Xi)\le Cn^{-9}$. The points $0$ and $1$ are common knots too. So any two neighbours $a<b$ in this list have $b-a\le C_fn^{-1/3}\log^9n$. The interval $[a,b]$ contains at least $R$ units of a block. So $nP[a,b]\ge c_fn^{2/3}$, and off $\Xi$ $|W|\le\frac14P$ for it. Lemma 3 applies for large $n$. At the ends $0$ and $1$ continuity of $f$ on $[0,1]$ is enough. For fixed $n$ the first probability is multiplied by at most $C\sqrt n$. $\blacksquare$

## 4. Proof of Theorem 1

**Claim.** There are variables $Z_n\ge0$ with $\|Z_n\|_2=o(\sqrt n)$ such that almost surely for all minimizers $P,Q$
$$
\Bigl|m(P)-m(Q)-\sum_k\bigl(m_{S_k}(P)-m_{S_k}(Q)\bigr)\Bigr|\le Z_n .
$$
Here $m_S$ counts the bins with first observation in $S$.

As in [NL, section 3], the support is covered by the flat intervals $S_k$, by intervals $U$ on which $f$ is strictly monotone and convex or concave, and by regular ends. In a regular end fix a compact interval $K_E$ as in [T, section 2]. It is chosen so far out that $f$ is convex beyond it. What lies beyond $K_E$ is the *outer part*. The interval $U$ that contains the end is cut at the outer end of $K_E$. "Count" means the supremum over all minimizers. The envelopes of [V, Lemma 1] bound this supremum. All norms below are for the Poisson model first.

### 4.1 One interval $U$

By reflection $k=|f'|$ is nondecreasing on $U=(\alpha,\beta)$, $\alpha\ge-\infty$. Use the exceptional pieces, the greedy cells and $\Lambda_n=\log^{20}n$ of [A, sections 6 and 14]. The exceptional pieces (top, bottom $[\alpha,y_0]$, and the set $T'$) have counts of norm $o(\sqrt n)$ there. The rest of $U$ consists of at most $C\log n$ intervals, the *components*. Each is a row of tame blocks and steps, and $N\ge\Lambda_n$ at the start of each cell.

*Oscillation.* On a cell that starts at $y$, $k\le2k(y)$ and the length is at most $C\ell(y)$. As $k\ell/f=N^{-1/2}$, $f$ varies on the cell by at most $CN(y)^{-1/2}f(y)$. In a run of steps $N$ falls geometrically and stays above $\Lambda_n$. So a run counts like one cell with $N=\Lambda_n$. **On $u_0+1$ consecutive tame blocks with the runs between them, $f$ varies by a factor $1+O(u_0\Lambda_n^{-1/2})=1+O(1/\log n)$.** The growth of $k$ does not matter, since Lemma 2 sees only the oscillation of $f$.

*Event $\Omega$.* $\Xi$ does not occur, and every $u_0$ consecutive tame blocks of $U$ contain one with $S_I$. A tame block has $nP(I)\ge c\Lambda_n$, so there are at most $n$. As in section 3 $\Pr(\Omega^c)\le Cn^{-9}$, and at most $C\sqrt n\,n^{-9}$ for fixed $n$. Counts are at most $N$, so $\Omega^c$ adds $o(1)$ to the norm.

*Agreement.* On $\Omega$ let $a<b$ be forced knots in two consecutive blocks with $S_I$ of one component. $[a,b]$ contains at least $R$ units of a block, so $nP[a,b]\ge c\Lambda_n$, and off $\Xi$ $|W|\le\frac14P$ for it. Lemma 3 applies. **So almost surely on $\Omega$ all minimizers agree in each component between its first and its last block with $S_I$.**

*What is left in a component:* the cells up to the first and from the last block with $S_I$. At each end these are at most $u_0+1$ tame blocks and as many runs. A block or a run that starts at $y$ has a count of norm at most $C\sqrt{N(y)}$. For a run after a block, $N(y)\le2N$ of this block.

* *At the top.* Fix $x_1\in U$. For $y\ge x_1$, $\ell(y)\le C_fn^{-1/3}$, so $N(y)\le C_fn^{2/3}$. In a run of steps $\ell$ falls geometrically. So a block and the run after it have together length at most $C_fn^{-1/3}$, and there are at least $c_fn^{1/3}$ tame blocks right of $x_1$. ($T'$ does not come there for large $n$.) For large $n$ the last $u_0+1$ tame blocks below $\beta-w_n$ lie to the right of $x_1$. Their total norm is at most $n^{1/3}\log^Cn$.
* *Next to $T'$.* Only if $f$ is increasing and $f(\alpha)=0$. On and to the left of $T'$, $f^2\le2k\Lambda_n^{3/2}/n$ at some point further right with $k\le\sup f/w_n$. So $f\le n^{-1/3}\log^Cn$. The probability of $\{x\in U:f(x)\le s\}$ is at most $C_fs^{\eta}$ with some $\eta>0$, since $U$ is bounded or has a moment. A tame block has $N\le CnP(I)$. So all blocks left of the last component of $T'$ have $N\le n^{1-\eta/4}$ for large $n$. To the right of the last component $N\le2\Lambda_n$ at the start, and $f$ changes little over $u_0+1$ blocks, while $k$ does not fall. So $N\le4\Lambda_n$ there. The total norm is at most $\log^Cn\cdot n^{1/2-\eta/8}$.
* *At the bottom $y_0$*, if $f(\alpha)>0$ or $f$ is decreasing. [A] gives $N(y_0)=o(n)$. As before $N\le2N(y_0)$ on the first $u_0+1$ blocks and runs. By [A, Lemma 4] the first $i$ blocks all fail to have $S_I$ with probability at most $Ce^{-ci^{1/8}}+Cn^{-20}$. By Hölder's inequality, with $L^3$ norms of counts, the norm is at most
$$
C\sqrt{N(y_0)}\sum_{i\le u_0+1}\bigl(e^{-ci^{1/8}}+n^{-20}\bigr)^{1/6}\le C\sqrt{N(y_0)}=o(\sqrt n).
$$

*Fixed $n$.* The first two items and the exceptional pieces use counts in sets whose probability tends to zero. So conditioning on $N=n$ costs a constant factor. For the third item fix $x_0\in U$. Let $S_I^*$ be $S_I$ with the right guard only up to $x_0$. It depends on data left of $x_0$, which have probability at most $1-c$. So again conditioning costs a constant factor. The first $u_0$ blocks are near $\alpha$. A violation of their right guard beyond $x_0$ is a deviation of $W$ of order one. Its probability is at most $e^{-c_fn}$.

### 4.2 A regular end

Notation of [T, sections 2 to 5]: $\lambda(x)=n|x|f(x)$, A-blocks with $y_j\asymp N_j=\lambda_j^{2/3}$ where $\lambda\ge\kappa_0$, B-blocks with $1\le y_j\le G_0$. $y_j$ is the expected number of observations. By [T, Lemma 6] none of $u$ consecutive blocks is decoupling with probability at most $Ce^{-c\sqrt u}$. The count in a block has $L^3$ norm at most $C\sqrt{y_j}$.

*A-blocks with $\lambda_j\ge\kappa_1$.* By [T, (3.1)] $f$ varies on an A-block by at most $C\lambda^{-1/3}f$, and its length is $C|x|\lambda^{-1/3}$. Let $u_j=\lfloor c_1\lambda_j^{1/3}\rfloor$. Over all $2u_j+1$ blocks from $j-u_j$ to $j+u_j$ together, $f$ varies by a relative amount of at most $C(2c_1+\kappa_1^{-1/3})$. So for $c_1(a,b)$ small, and then $\kappa_1$ large with $c_1\kappa_1^{1/3}\ge1$, it varies by at most a factor $1+\frac1{100}$ over all of them, and all of them are A-blocks. Let $\mathcal E_j$ be the event that there is a decoupling block among the $u_j$ blocks on each side, and that $W(J)\ge-\frac14P(J)$ for all intervals $J$ that contain block $j$ and end in these blocks. By the exponential inequality
$$
\Pr(\mathcal E_j^c)\le Ce^{-c\lambda_j^{1/6}} .
$$
On $\mathcal E_j$, if no bin contains $K_E$, all minimizers have the forced knots of the two blocks. By Lemma 3 they agree between them, so also in block $j$. By Hölder's inequality block $j$ adds at most $C\lambda_j^{1/3}e^{-c\lambda_j^{1/6}}$ to the norm. A dyadic shell meets at most $C(1+\lambda^{1/3})$ blocks [T, (2.8)], and $\lambda$ varies on it by a bounded factor. **So each shell adds at most $C$, however large $\lambda$ is.**

*Blocks closer than $u_j$ to $K_E$.* Use the $i$ blocks between $j$ and $K_E$ in place of $u_j$. They add at most $C_fn^{1/3}\sum_ie^{-c\sqrt i}\le C_fn^{1/3}$.

*Other blocks.* The remaining A-blocks have $\lambda_j\le\kappa_1$ and add at most $C$ per shell. The B-blocks and the last piece hold at most $nP\{\lambda\le K_0\}+C$ expected observations, and each B-block at least one, short ones too [T, section 2]. So they add at most $C(nP\{\lambda\le K_0\}+1)$.

*Sum.* Let $P_i$ be the probability of the shell $2^i\le|x|<2^{i+1}$. There $\lambda\asymp nP_i$. The norm of the difference in the outer part is at most
$$
C_f\Bigl(1+n^{1/3}+\sum_i\min(1,nP_i)\Bigr). \tag{4.1}
$$
Now $\min(1,nP_i)\le\sqrt{nP_i}\cdot\min\bigl((nP_i)^{1/2},(nP_i)^{-1/2}\bigr)$. The last factor is at most $1$ and tends to $0$ for each $i$. By (S) $\sum\sqrt{P_i}<\infty$. So the sum is $o(\sqrt n)$ by dominated convergence.

*Fixed $n$.* Let $\kappa_-$ be the inner end point of $K_E$. If no bin contains $K_E$, every bin that meets the outer part starts beyond $\kappa_-$, and the proofs of [T, Lemmas 2 and 4] use the left guard only at the left end of such a bin. So ask for the guards only from $\kappa_-$ on. The events become larger, and the bounds of [T, Lemma 6] remain. Then everything above except "no bin contains $K_E$" depends on data beyond $\kappa_-$. Choose $K_E$ with some probability of the end left on the inner side. Then these data have probability at most $1-c$, and conditioning costs a constant factor. The exception has probability $Cn^{-9}$, and there counts are at most $n$.

### 4.3 End of the proof

The sum of the parts in 4.1 and 4.2 is $Z_n$. Intervals with $f=0$ hold no observations. This proves the claim.

Take for $P$ a minimizer with $m^+$ bins, and for $Q$ one with $m^-$ bins. $P$ uses every meeting: a knot there is free, both parts have the old height and are occupied, and so $m$ would grow. So $m_{S_k}(P)$ is the count of [NL, (3.3)]. $Q$ has at most three bins with first observation in $S_k$, since dropping the knots between the first and the last one in $S_k$ is free [V, section 7]. Hence
$$
m^+-m^-=\sum_km^+_{S_k}+O(Z_n+3K). \tag{4.2}
$$
By [NL, section 3.3 and 3.4] $(m^+_{S_k}/\sqrt n)_k\Rightarrow(\sqrt{p_k}R_k)_k$ with independent limits, in both models. The squares are uniformly integrable by [V, Lemma 1], used with a higher exponent. So first and second moments converge. In [NL, section 3.4] the normal part comes from the windows, which are asymptotically independent of the data in the flat intervals. This gives the joint statement. $\blacksquare$

*Proof of the corollary.* Merge all adjacent bins of equal height in a minimizer. $H$ does not change. So the new partition $P'$ is a minimizer too, with $m^{\rm vis}(H)$ occupied bins, and $m^{\rm vis}(H)\ge m^-$. On $S_k$ $f$ is a constant $c$. Dropping the knots between the first and the last one in $S_k$ is free. The loss there is $\sum h_i(H_i-c)^2$, and the mean height is kept. So by strict convexity the bins between these knots have equal heights, and $P'$ has at most one such bin. So $P'$ has at most three bins with first observation in $S_k$. The claim for $P'$ and $Q$ gives $m^{\rm vis}(H)-m^-\le Z_n+3K$ for all $H$ at once. The limit is that of $m^-$. $\square$

## 5. Checks

* **Search for a tie that Lemma 2 forbids.** $f_t(x)=1+t(x^2+\frac x2-\frac7{12})$ on $[0,1]$ with a fixed sample. When $t$ moves, the minimizer changes its type at some values of $t$. There two types tie. Both were found by dynamic programming on a grid of knots in the gaps, then refined by numerical minimization and bisection in $t$. In all 320 ties found ($n=3,6,10$, $0.02\le t\le1.6$) at least one of the two minimizers had a knot with nonzero force that the other does not have. In 271 of them the numbers of knots differ. So ties do occur at special parameters, and Lemma 1 is what gives them probability zero. All these $t$ are outside the range $\operatorname{osc}f<\frac1{72}\inf f$. So this tests more than Lemma 2 claims, and the constant $72$ is probably far from necessary. At $t=0$, the uniform density, the program does find ties with stationary knots only, as it should. This is a numerical check with rounding, not a proof.
* **The example of section 1** was checked for $\epsilon=0.1$ on 300 samples, on a grid of knots. One bin was optimal in all of them, among them all 160 with one observation in each half.

* **Ties without flat pieces** ([program](../sim/ties/ties.cpp)). Share of samples with $m^+>m^-$, bins on $[0,1]$. The edges lie on a grid of 800 cells for $n=2$ (1000 samples) and 2400 cells for $n=4$ (800) and $n=8$ (500).

| Density | $n=2$ | $n=4$ | $n=8$ |
|---|---:|---:|---:|
| Line $1+0.8(x-\frac12)$ | 0 | 0 | 0 |
| Triangle with peak at $0.37$, zero at the ends | 0 | 0 | 0.004 |
| Quadratic, $\psi=x(x-1)(x-r)$, $\kappa=0.8$, $r=0.309\ldots$ irrational | 0 | 0 | 0.002 |
| The same, $r=\frac14$ | 0 | 0.060 | 0.010 |
| The same, $r=\frac12$ (symmetric) | 0.497 | 0.053 | 0.030 |
| $6x(1-x)$ (symmetric) | 0.441 | 0.103 | 0.026 |
| Symmetric triangle, zero at the ends | 0.444 | 0.006 | 0.002 |
| Symmetric triangle, from $0.8$ to $1.2$ | 0.476 | 0.136 | 0.018 |

  These numbers are rough. The grid makes some false ties and misses some true ones: on 800 cells the last row has $0.065$ at $n=4$. The entries $0.002$ and $0.004$ are one or two samples and may be false. At $n=16$ on 800 cells even the line shows $0.015$, so nothing is reported there.

## 6. What is open

* **Regular ends without (S) that are not analytic near infinity.** (For analytic tame ends this is settled, see [section 1](#1-result).) (4.1) gives only $\|\cdot\|_2=O(n^{1/a})$. What is missing concerns shells with a bounded number of expected observations. There are about $n^{1/a}\ge\sqrt n$ of them, and $f$ is not nearly constant between forced knots. Lemma 2 says nothing there. It is enough that almost surely two minimizers agree between any two common knots at observations, if the bins between are occupied. This is proved and checked for tails proportional to $1/(x\log^ax)$, every $a>1$ ([proof](../reviews/count-gap-referee.md), [check](../reviews/count-gap-heavy-tails.md)). For tails that are analytic near infinity with $xf'/f\to-1$ and two more regularity conditions it is proved in section 4 of the second report, and [refereed](../reviews/count-gap-tame-referee.md). Tame ends that fail (S) satisfy these conditions. If the end is not analytic, the zero set of the difference of two chains might contain an open set.
* **Almost sure uniqueness for each $n$** if $f$ is strictly monotone. Lemma 1 reduces it to minimizers that differ only by stationary knots. I have neither a proof nor a counterexample when $\operatorname{osc}f$ is not small. Take bins on $[0,1]$. The loss of a partition with stationary knots only does not change if the observations move a little inside the gaps. So a tie between two such minimizers, if it occurs for some $f$ and one sample, has positive probability for this $f$. I cannot exclude it. For linear densities $1+t(x-\frac12)$, $0<|t|<\frac12$, the report, section 3, has an argument for uniqueness for all but countably many $t$. It is not checked either.
* **Ties for large $n$.** (For positive, $C^2$, strictly monotone $f$ on $[0,1]$ the probability is at most $Ce^{-cn^{1/6}}$, see [gap-smooth.md](gap-smooth.md).) For tame $f$ that is constant on no interval, does $\Pr(m^+\ne m^-)$ tend to $0$, and how fast? It is expected ([section 1](#1-result)), but Theorem 1 gives $o(\sqrt n)$ only.
* **A rate.** For general $f$ the proof gives none, because of the bottom of $U$. If $f\ge c$ and $c\le|f'|\le1/c$ on every piece in $[0,1]$, the same proof gives $\|m^+-m^-\|_2\le n^{1/3}\log^Cn$, and all of it comes from the ends of the pieces.
* **Weakest step.** Section 4.1, which relies on the accounting of cells in [A, section 6]. Lemmas 1 and 2 are self-contained.

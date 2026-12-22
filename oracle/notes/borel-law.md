# The Borel law for bin contents

Track A of [count-plan.md](count-plan.md). Proof of conjecture 4 of [count-law.md](count-law.md) for the
linear density, following the [sketch](../reviews/borel-review.md).

**Verdict.** The sketch is correct. No step fails. The written proof below needs less than the sketch
used: of the two count bounds only the lower one.

**Status.** The main theorem is verified in Lean, by a slightly different choice of block length
([statement](../lean/BorelCounts/TotalVariation.lean)). The extensions in section 8 and the criterion in section 9 are not formalized. A separate [referee pass](../reviews/borel-referee.md) by another agent has checked the proof and found the
theorem correct. The text was then repaired at the six points raised there, and a second pass found the repairs correct. The two inputs
(I1) and (I2) in section 2 are Lean-verified. Section 8 has extensions, each with its own proof. Section 9 is a criterion for other densities.

## 1. Statement

Let $f(x)=1/2+x$ on $[0,1]$, $F$ its CDF, $X_1,\dots,X_n$ iid from $f$, and $L=\int_0^1(H-f)^2$ for the
histogram $H$ of an interval partition. Almost surely the observations are distinct and lie in $(0,1)$.

**Class.** A partition is a finite list of knots $0=x_0<\dots<x_K=1$ with a count $c_j$ at each knot:
$c_0=0$, $c_K=n$, and $c_j$ is the number of observations in $[0,x_j)$ or in $[0,x_j]$. These differ only
if $x_j$ is an observation. Bin $j$ has mass $(c_j-c_{j-1})/n$. Ordinary partitions use $[0,x_j)$.
By [step-counts.md](step-counts.md), section 1, this class is the closure of the ordinary one with occupied counts
preserved, and $L$ attains its minimum $L_*$ in it. $L_*$ is also the ordinary infimum.

For a partition $P$ let $m(P)$ be the number of occupied bins and $D_k(P)$ the number of bins with exactly
$k$ observations. Put
$$
p_k=\frac{e^{-k}k^{k-1}}{k!},\qquad k\ge1 .
$$

**Theorem.** As $n\to\infty$,
$$
\sup_{P:\,L(P)=L_*}\ \sum_{k\ge1}\Bigl|\frac{D_k(P)}{m(P)}-p_k\Bigr|\ \longrightarrow\ 0\quad\text{in probability}.
$$

So a uniformly chosen occupied bin has the Borel(1) law in the limit, in total variation and for all
minimizers at once. An observation chosen at random lies in a size-biased bin, which is a different question.
Here $n/m\asymp n^{1/3}\to\infty$, in line with $\sum kp_k=\infty$.

"In probability" means: for each $\epsilon>0$ there are events of probability at least $1-\epsilon$ on which the
bound holds for every $P$ considered. No measurable choice of $P$ is needed.

## 2. Inputs

$T=n^{1/3}$. Constants $C,c>0$ may change and never depend on $n$ or on the partition.

**(I1) Tube lemma, fixed sample size.** In the time $y=nF(x)\in[0,n]$ let $N(y)$ count the observations up to
$y$ and $W(y)=N(y)-y$. For each deterministic interval $J\subset[0,n]$ with length
$1\le\ell\le n/2$ there is a variable $Q_J\ge1$ with $\mathbb E Q_J^4\le C$ such that almost surely
$$
\bigl|\{y\in J:|W(y)-u(y)|\le r\}\bigr|\le Q_J\,r\sqrt\ell
$$
for **all** absolutely continuous $u$ on $J$ with $\int_J(u')^2\le1$ and all $1\le r\le\sqrt\ell$.

*Source.* Lemma 1 of the [draft](../note/count-growth.tex) and `fixed_sample_envelope` in
[FixedSample.lean](../lean/Count/FixedSample.lean), which already includes the passage from the Poisson process to $n$ observations.
The rescaling is $s=(y-y_0)/\ell$, $\varepsilon=\ell^{-1/2}$, $Z=(W-W(y_0))/\sqrt\ell$,
$\bar u=(u-W(y_0))/\sqrt\ell$, $a=r/\sqrt\ell$. It preserves the energy, and
$\varepsilon\le1$ iff $\ell\ge1$, while $\varepsilon\le a\le1$ iff $1\le r\le\sqrt\ell$. **One observation is exactly the smallest radius allowed.** The Lean statement is for $1/2+x$ but concerns the uniform variables $F(X_i)$, so it applies to every continuous $F$.

**(I2) Lower count bound.** For some $c>0$, with probability tending to one,
$m(P)\ge cT^2$ for all ordinary $P$ with $L(P)\le L_*+cn^{-3}$. (Part 2 of the draft's theorem, `occupied_lower` in Lean.)
It holds for minimizers in the class too, since each is a limit of ordinary partitions with the same $m$ and converging loss.

**(I3) Split identity.** Split a bin $[l,r)$ at $x$, with $a=x-l$, $b=r-x$, $w=a+b$. Let $A$ be the fitted CDF, $\nu/n$ the
empirical CDF used at $x$ and $z=A(x)-\nu/n$. The heights change by $-z/a$ and $z/b$. Hence, with $\bar f_1,\bar f_2$ the means of $f$ on the two parts,
$$
L_{\rm old}-L_{\rm new}=2z(\bar f_2-\bar f_1)-\frac{z^2w}{ab}=\frac{w}{ab}\,z(ab-z),
\tag{2.1}
$$
the last step because $\bar f_2-\bar f_1=w/2$. It uses only the masses, so it holds in the enlarged class.

**(I4) Poisson facts.** Let $N$ be a rate-one Poisson process. Conditioned on $N(n)=n$, its restriction to $[0,n]$ has the law of
the transformed sample. Since $\Pr(N(n)=n)\ge c/\sqrt n$, any event has conditional probability at most $C\sqrt n$ times its probability.
The maximal inequality is
$\Pr(\sup_{y\le b}|N(y)-y|\ge s)\le2\exp\{-s^2/(2b+2s/3)\}$.

## 3. Ranks and energy

Let $B(y)=nA(x)$ and $u(y)=B(y)-y$. Then $B$ is nondecreasing and continuous, and at a knot $B$ equals its count $c_j$, so
$|W-u|\le1$ there. Since $dB/dy=H/f$ and $f\ge1/2$,
$$
E(P):=\int_0^n(u')^2dy=n\int_0^1\frac{(H-f)^2}{f}dx\le2nL(P).
$$
The regular histogram with $\lceil T\rceil$ bins has $n\,\mathbb E L\le CT$. So
$$
\sup_{L(P)=L_*}E(P)\le2nL_*=O_P(T).\tag{3.1}
$$

Let $R(P)=\{c_0,\dots,c_K\}$ as a **set**. A count repeats exactly when a bin is empty, so the occupied bin sizes, in
order, are the consecutive differences of $R(P)$, and $m(P)=|R(P)|-1$. For $i\in R(P)$ let $y_i$ be the leftmost knot with count $i$.
Then $y_i$ is strictly increasing in $i$ and
$$
B(y_i)=i,\qquad y_i=i-u(y_i).\tag{3.2}
$$

For a finite set $S$ of integers let $d_k(S)$ be the number of consecutive differences equal to $k$. So
$D_k(P)=d_k(R(P))$. Inserting one element removes at most one difference and creates at most two, so
$$
|d_k(S)-d_k(S')|\le2|S\triangle S'|,\qquad \textstyle\sum_k|d_k(S)-d_k(S')|\le3|S\triangle S'|.\tag{3.3}
$$

**Lemma 1 (forced contact).** Let $P$ be a minimizer. Let $V$ be an open interval of times, with closure in $[0,n]$, containing no observation, so
$N\equiv i$ on $V$. If $B<i$ at the left end of $V$ and $B>i$ at the right end, then $V$ contains a knot with count $i$.

*Proof.* A knot in $V$ is not an observation, so its count is $i$. Suppose there is none. Then one bin $[l,r)$ covers $V$, and it is
occupied since $B$ is not constant on it. Let $y^*\in V$ have $B(y^*)=i$. Slightly to the right of it, still in $V$,
$z=(B-i)/n$ is positive and as small as we like, while $ab$ stays bounded below. By (2.1) splitting there lowers $L$ strictly. Both new bins have mass
$\ge0$, since the counts at $l$ and $r$ are integers below and above $i$. Contradiction. $\square$

Neither empty bins nor observations at knots need separate treatment: empty bins cannot cover $V$, and $V$ has no observation.
(In fact a minimizer has no empty bin after an occupied one: such a pair is a split with $z<0$ in (2.1), and merging gains. For two bins of equal height $z=0$, and merging is neutral.)

## 4. Time in a tube around the fitted curve

**Lemma 2.** For each $\Lambda\ge1$ there is $C_\Lambda$ with, for all $n\ge2$ and deterministic $r\ge1$,
$$
\mathbb E\sup_{P:\,E(P)\le\Lambda T}\bigl|\{y\in[0,n]:|W-u|\le r\}\bigr|\le C_\Lambda T^2r ,
$$
where the supremum is replaced by the measurable bound constructed in the proof.

*Proof.* Cut $[0,n]$ into $\lceil T\rceil$ equal roots, of length at most $T^2$ and at most $n/2$. Bisect an interval while its energy exceeds one and its
length is at least two. At depth $j$ the length is $\ell_j\le T^22^{-j}$, always $\ge1$, and there are $M_j\le2T2^j$ candidates.
On a selected leaf of length $\ell$ the time in the tube is at most $2Q_Jr\sqrt{\ell}$:

- energy at most one and $r\le\sqrt\ell$: by (I1);
- $r>\sqrt\ell$: trivially at most $\ell\le r\sqrt\ell$;
- energy above one, hence $\ell<2$: trivially at most $\ell\le2r\sqrt\ell$.

Leaves at depth $j\ge1$ are children of disjoint intervals of energy above one, so at most $2\Lambda T$ are selected, and at most $\lceil T\rceil$ at depth 0.
Whatever the selection, the sum of $Q_J$ over it is at most the sum of the $q=\lceil 2\Lambda T\rceil$ largest candidates. By Hölder and Jensen its expectation is at most
$q^{3/4}\bigl(\sum_J\mathbb EQ_J^4\bigr)^{1/4}\le C_\Lambda T^{3/4}(T2^j)^{1/4}$. Multiply by $2r\sqrt{\ell_j}$:
$$
C_\Lambda\,T2^{j/4}\cdot rT2^{-j/2}=C_\Lambda T^2r\,2^{-j/4}.
$$
Sum over $j$. $\square$

The envelopes $Q_J$ belong to deterministic candidates, so the leaves may depend on the data and on $P$.

## 5. Blocks

Parameters: a length $b$ and a mesh $\delta$ with
$\log n\le b\le T$ and $1/b\le\delta\le1/12$. Cut $[0,n]$ into blocks $[qb,(q+1)b)$, the last one possibly shorter and closed. Fix $\Lambda$.
By (I4) and a union bound over at most $n$ blocks, with probability tending to one every block $I$ satisfies
$$
\operatorname{osc}_IW\le C\sqrt{b\log n},\qquad \#\{\text{observations in }\bar I\}\le Cb .\tag{5.1}
$$
(The failure probability per block is $n^{-A}$ with $A$ as large as we like, which pays for $C\sqrt n$.)

Take $P$ with $E(P)\le\Lambda T$. For a block $I$ put $S_I=\{i\in R(P):y_i\in I\}$. As $y_i$ increases with $i$, the $S_I$ are successive segments of $R(P)$.

**Bad blocks:** $\operatorname{osc}_Iu>\delta$. By Cauchy–Schwarz each has energy above $\delta^2/b$, so there are
$$
J_{\rm bad}\le\Lambda Tb/\delta^2.\tag{5.2}
$$
Each has $|S_I|\le Cb$, since the counts at knots in $I$ lie between the counts at its two ends.

**Active blocks:** good blocks with $S_I\ne\emptyset$. Such a block contains a knot, where $|W-u|\le1$. So by (5.1) it lies entirely in the tube
of radius $r_b=C\sqrt{b\log n}$. By Lemma 2 their number satisfies, uniformly over $P$,
$$
J\le1+\frac{C\,O_P(T^2r_b)}{b}=O_P\Bigl(1+T^2\sqrt{\frac{\log n}{b}}\Bigr).\tag{5.3}
$$

## 6. A deterministic level

Let $I$ be active and $\theta\in\delta\mathbb Z$ a level with $\sup_I|u-\theta|\le2\delta$. It exists, and $|\theta|\le n+1$ as $|u|\le n$. Put $t_i=i-\theta$ and
$$
R_{I,\theta}=\{i\in\mathbb Z:t_i\in I,\ N(t_i)=i\}.
$$
This set depends on $P$ only through the choice of the pair $(I,\theta)$.
Let $\mathcal X_{I,\theta}$ be the number of observations within $3\delta$ of $\{t_i:t_i\in I\}$.

**Lemma 3.** $|S_I\triangle R_{I,\theta}|\le2+\mathcal X_{I,\theta}$.

*Proof.* If $i\in S_I$ then $|y_i-t_i|\le2\delta$ by (3.2). So every $i$ in $S_I\cup R_{I,\theta}$ has $t_i$ in $I$ or within $2\delta$ of it.
The $t_i$ have spacing one and $5\delta<1$, so at most one $i$ per edge of $I$ has $t_i$ within $2\delta$ outside or $3\delta$ inside that edge. Drop these at most two.
For the others the window $V_i=(t_i-3\delta,t_i+3\delta)$ lies in $I$. These windows are disjoint since $6\delta<1$. Suppose $\bar V_i$ has no observation, so $N$ is constant on it.

- If $i\in S_I$, then $y_i\in V_i$ is not an observation, so $N(t_i)=N(y_i)=i$ and $i\in R_{I,\theta}$.
- If $i\in R_{I,\theta}$, then $N\equiv i$ on $V_i$, and $B=y+u$ satisfies $B(t_i-3\delta)\le i-\delta$ and $B(t_i+3\delta)\ge i+\delta$. By Lemma 1 there is a knot of count $i$ in $V_i$.
  Its leftmost companion $y_i$ has $B(y_i)=i$, hence $y_i>t_i-3\delta$. So $y_i\in V_i\subset I$ and $i\in S_I$.

Thus every remaining $i$ in the symmetric difference has its own observation in its own $\bar V_i$. $\square$

An empty bin has $u'=-1$, so inside a good block it is shorter than $\delta$. The proof does not need this.

**Uniformity in the level.** For a fixed pair $(I,\theta)$ the windows have total length at most $6\delta(b+1)$. So $\mathcal X_{I,\theta}$ is dominated by a Poisson variable with that mean.
There are at most $n^4$ pairs. By (I4) and a union bound, with probability tending to one,
$$
\mathcal X_{I,\theta}\le C(b\delta+\log n)=:\Delta\quad\text{for all pairs at once.}\tag{6.1}
$$
This is why the level may be chosen after seeing the data.

## 7. Renewal count and conclusion

**First returns.** Fix $(I,\theta)$ and let $N$ be the unconditioned process on $[0,\infty)$. For consecutive integers $i$ with $t_i\ge0$ the sequence
$N(t_i)-i$ is a random walk with increments $\mathrm{Pois}(1)-1$, and $R_{I,\theta}$ lists its zeros with $t_i\in I$. Take the first zero with $t_i\ge0$ at or
after the left end of $I$. It is almost surely finite, since the walk is recurrent. By the strong Markov property the successive return times $\xi_1,\xi_2,\dots$ after it are iid. If this zero lies beyond $I$, then
$R_{I,\theta}=\emptyset$ and (7.1) below is trivial. These events concern $N$ on all of $[0,\infty)$, and the factor $C\sqrt n$ in (I4) applies to them as well.

The walk is back at zero after $j$ steps with probability $a_j=e^{-j}j^j/j!$, $a_0=1$. Let $\mathcal T(z)=\sum_{k\ge1}k^{k-1}z^k/k!$, which solves $\mathcal T=ze^{\mathcal T}$ by
Lagrange inversion. Differentiating, $z\mathcal T'=\mathcal T/(1-\mathcal T)$, so $\sum_jj^jz^j/j!=1+z\mathcal T'=1/(1-\mathcal T)$. Therefore
$\sum_ja_js^j=1/(1-\mathcal T(s/e))$, and the renewal equation gives
$$
\Pr(\xi_1=k)=[s^k]\,\mathcal T(s/e)=p_k,\qquad \sum_kp_k=\mathcal T(1/e)=1.
$$

**All prefixes.** Hoeffding's inequality for $\mathbf 1\{\xi_j=k\}$, $j\le q$, and a union bound over $q\le b+2$, $k\le n$ and the at most $n^4$ pairs, followed by (I4), give with probability tending to one
$$
\Bigl|\#\{j\le q:\xi_j=k\}-p_kq\Bigr|\le C\sqrt{q\log n}\quad\text{for all }q\le b+2,\ k\le n,\ (I,\theta).
$$
Let $h=|R_{I,\theta}|\le b+1$. The differences of $R_{I,\theta}$ are exactly $\xi_1,\dots,\xi_{h-1}$. Take $q=(h-1)_+$, which is allowed although $h$ is random and depends on the $\xi_j$:
$$
|d_k(R_{I,\theta})-p_k(h-1)_+|\le C\sqrt{h\log n}\quad\text{for all }k\le n,\ (I,\theta).\tag{7.1}
$$
So truncation at the block edge causes no bias. The one return that crosses the edge is counted separately below.

**Summation.** On the intersection of these events take any $P$ with $E(P)\le\Lambda T$ that satisfies Lemma 1. Sum over blocks:

- $D_k(P)=\sum_Id_k(S_I)$ up to one difference per nonempty block, and $m(P)=\sum_I|S_I|-1$;
- bad blocks contribute at most $Cb\,J_{\rm bad}$ to either;
- in active blocks replace $S_I$ by $R_{I,\theta_I}$, at cost $2(2+\Delta)$ in $d_k$ by (3.3), and use (7.1).

With $h_I=|R_{I,\theta_I}|$ we have $\sum h_I\le m(P)+1+J(2+\Delta)$, and $\sum\sqrt{h_I}\le(J\sum h_I)^{1/2}$. Hence for all $k\le n$ and all such $P$
$$
|D_k(P)-p_km(P)|\le C\Bigl\{\frac{\Lambda Tb^2}{\delta^2}+J\,(b\delta+\log n)+\sqrt{J\log n\;m(P)}+1\Bigr\}.\tag{7.2}
$$
For $k>n$ the left side is at most $p_km\le n^{-3/2}m$.

**Choice.** Let $b=\lceil(\log n)^8\rceil$ and $\delta=1/b$. By (5.3) $J=O_P(T^2(\log n)^{-7/2})$. By (I2) $m(P)\ge cT^2$. Dividing (7.2) by $m(P)$, the terms are
$$
O(T^{-1}(\log n)^{32}),\qquad O_P((\log n)^{-5/2}),\qquad O_P((\log n)^{-5/4}).
$$
So $\sup_P\sup_k|D_k/m-p_k|\to0$ in probability. By (3.1), $\Lambda$ can be chosen so that all minimizers are covered with probability as near one as we like. Finally, $D_k/m$ and $p_k$ are both probability vectors, so
$$
\sum_k\Bigl|\frac{D_k}m-p_k\Bigr|=2\sum_k\Bigl(p_k-\frac{D_k}m\Bigr)_+\le2K\sup_k\Bigl|\frac{D_k}m-p_k\Bigr|+2\sum_{k>K}p_k .\tag{7.3}
$$
Let $n\to\infty$, then $K\to\infty$. $\blacksquare$

## 8. Extensions

These are separate from the theorem. Each is proved here, with the same status. The count bound in 8.4(a) is not covered by Lean.

### 8.1 A rate, and growing $k$

Take $b=n^{4/45}$ and $\delta=b^{-3/4}$ in (7.2) and (5.3). All three terms are then $O_P(n^{-1/45}(\log n)^{3/4})$ after division by $T^2$, so
$$
\sup_P\sup_k\Bigl|\frac{D_k}m-p_k\Bigr|=O_P(\epsilon_n),\qquad\epsilon_n=n^{-1/45}(\log n)^{3/4}.
$$
Since $\sum_{k>K}p_k\le CK^{-1/2}$, (7.3) with $K=\epsilon_n^{-2/3}$ gives total variation $O_P(\epsilon_n^{1/3})=O_P(n^{-1/135}(\log n)^{1/4})$.
As $p_k\asymp k^{-3/2}$, also $D_k/(mp_k)\to1$ uniformly in $k\le K_n$ if $K_n=o(\epsilon_n^{-2/3})$, for example $K_n=n^{0.014}$.
The exponents are not optimized and are surely far from the truth.

### 8.2 Consecutive bins are asymptotically independent

Let $S_1,\dots,S_m$ be the occupied bin sizes from left to right. For fixed $q$ and $k_1,\dots,k_q$, uniformly over minimizers,
$$
\frac1m\#\{j\le m-q+1:(S_j,\dots,S_{j+q-1})=(k_1,\dots,k_q)\}\to p_{k_1}\cdots p_{k_q}\quad\text{in probability.}
$$
*Proof.* Replace $d_k$ by the count of this pattern. An insertion changes it by at most $2q+1$, and each junction between blocks costs at most $q$. In (7.1) apply Hoeffding
within each residue class of $j$ modulo $q$, where the patterns of the iid $\xi_j$ are independent. The rest is unchanged. $\square$

So the local picture of an optimal histogram is an iid Borel(1) sequence.

### 8.3 Bin widths: most bins are locally calibrated

For a bin $G$ let $\bar f_G$ be the mean of $f$ on it, $H_G$ its height. For some deterministic $\delta_n\to0$, uniformly over minimizers, all but a vanishing share of the occupied bins satisfy
$$
\bigl|\,nF(G)-\#G\,\bigr|\le4\delta_n,\qquad |H_G/\bar f_G-1|\le5\delta_n .
$$
*Proof.* Take $\delta_n=\delta=1/b\le1/20$. If two consecutive ranks $i<i'$ lie in the same $S_I$, $I$ active, the bin between them runs from the last knot of count $i$ to the first of count $i'$. Both lie in $I$ and satisfy
$B(y)=y+u(y)$, so they are within $2\delta$ of $t_i$ and $t_{i'}$. The other bins number at most $Cb(J_{\rm bad}+1)+J=o_P(T^2)$. Finally $H_G/\bar f_G=\#G/(nF(G))$. $\square$

A bin with one observation is typically an interval of width close to $1/(nf)$ around it.

### 8.4 Near-minimizers: the sharp tolerance is $o(n^{-7/3})$

**Theorem.**
(a) If $\tau_n=o(n^{-7/3})$, the theorem of section 1, 8.2 and 8.3 hold with the supremum over all $P$ with $L(P)\le L_*+\tau_n$.
(b) For every $c>0$ the theorem of section 1 fails with $\tau_n=cn^{-7/3}$.

This includes all ordinary partitions within $o(n^{-7/3})$ of the infimum, so no closure is needed. It is a factor $n^{2/3}$ weaker than the tolerance $cn^{-3}$ in the draft.

*Proof of (a).* Since $n\tau_n\to0$, (3.1) is unchanged. Two places need the tolerance.

*Quantitative forced contact.* In Lemma 3 suppose $i\in R_{I,\theta}$, $\bar V_i\subset I$ has no observation and no knot lies in $V_i$. One bin covers $V_i$. There
$u$ varies by at most $4\delta$, so $B$ rises by between $2\delta$ and $10\delta$ over a time $6\delta$, a length in $x$ between $4\delta/n$ and $12\delta/n$. Hence its height is $H_0\le3$. Let $x_0$ be the
contact. The counts at the bin ends are at most $i-1$ and at least $i+1$, so $x_0$ is at least $1/(3n)$ from both ends. Pick $x$ right of $x_0$ with
$z(x)\in[\kappa n^{-2},2\kappa n^{-2}]$, $\kappa=1/72$. For large $n$ it lies in $V_i$, as $nz\le2\kappa/n<\delta$. Also $H_0\ge1/6$, so $x-x_0=O(n^{-2})$, $a\ge1/(3n)$ and $b\ge1/(6n)$. Then $z\le ab/2$ and by (2.1) the gain is at least
$wz/2\ge\kappa/(6n^3)$.

Insert such a knot for every missing $i$, one after another. A split at $x$ moves $B$ by at most $nz\le2\kappa/n$ on that bin only. There are at most $CbJ=O_P(T^2\sqrt{b\log n})$ missing $i$, so $B$ moves by $o(\delta)$ in total. The windows are
disjoint. So the estimate applies at every step with slightly changed constants, and each step gains at least $cn^{-3}$. The total gain is at most $\tau_n$. Hence
$$
\#\{\text{missing }i\}\le C\tau_nn^3=o(T^2),
$$
which is added to the right side of (7.2).

*Lower count bound.* **Not covered by Lean:** `occupied_lower` assumes a tolerance $cn^{-3}$. We need $m(P)\ge cT^2$ for all $P$ with $L(P)\le L_*+\tau$, where $\tau=c'n^{-7/3}$ and $c'$ is small. This is the
draft's section "Forcing many bins by local changes" with the following changes. The good blocks and their frequency depend only on the sample. The tolerance enters at four places:

1. *Buffer knots.* If a buffer of a good block had no interior knot, one split would gain at least $c/n$. This exceeds $\tau$ for large $n$, so the knots are there.
2. *Local energy.* Replace $P$ between the two buffer knots of one good block by the draft's comparison partition. The total loss falls by at most $\tau$, so there $nL(P)\le C'd^3+n\tau$, with $n\tau=c'n^{-4/3}\to0$. Each block is compared separately, so
   $\tau$ is not shared between blocks. The smallness conditions of the draft's crossing lemma then hold as before.
3. *Heights.* A bin in this region with $H_0>3$ has $wH_0\ge1/n$ and costs $nL\ge nwH_0^2/4\ge H_0/4>3/4$. This is more than $C'd^3+n\tau$ for small $d$.
4. *Separating crossings.* Two robust crossings in one bin allow a gain of order $n^{-3}$ only, which is **below** $\tau$. So bins may now hold several crossings, and we count how many.

By 1 to 3 and the draft's crossing lemma, with probability tending to one there are at least $c_2T^2$ robust crossings, simultaneously for all these $P$: observations $s$ with $B-N>\beta$ just before and $B-N<-\beta$ at $s$, all in bins of height at most 3.

For 4, argue as follows. Keep $\lceil c_2T^2\rceil$ of them. If they lie in $q$ bins, there are at least $c_2T^2-q$ pairs $s<s'$ of neighbours in a common bin.
Split once inside each pair, one after another, with $z\in[\kappa'n^{-2},2\kappa'n^{-2}]$ right of the last zero of $B-N$ in $(s,s')$, as in the draft. Let $B'$ be the current curve.
All splits together move it by $O(T^2/n)=o(1)$, so the margins stay above $\beta/2$. The current bin contains $[s,s']$, which has length at least $2\beta/(3n)$ because $B$ must rise by $2\beta$ at slope at most $3n$. So its height differs from the original one by $o(1)$ and is at most 4.
There is no observation between the zero and $x$, since it would force a later zero. Hence $a,b\ge\beta/(9n)$ and, for $\kappa'\le\beta^2/324$, the gain is at least $\beta\kappa'/(9n^3)$. The gains add up to at most $\tau$. Therefore
$(c_2T^2-q)\,\beta\kappa'/(9n^3)\le\tau=c'T^2/n^3$, and $m(P)\ge q\ge c_2T^2/2$ for small $c'$. $\square$

*Proof of (b).* Let $P$ be a minimizer. By 8.2 and 8.3 it has at least $\frac13e^{-2}m$ disjoint pairs of adjacent bins with one observation each and with widths at most $4/n$, with probability tending to one. (They are adjacent since
$P$ has no empty bin after an occupied one.) By (2.1) merging such a pair costs $\frac w{ab}z(ab-z)\le wab/4\le32n^{-3}$. The draft's upper count bound holds in
expectation, so for each $\epsilon>0$ there is $C_\epsilon$ with $m\le C_\epsilon T^2$ with probability at least $1-\epsilon$. Fix $\epsilon=1/2$ and merge $\lfloor\eta m\rfloor$ pairs with a fixed $\eta<e^{-2}/3$. On that event the cost is at most
$32C_\epsilon\eta n^{-7/3}$, which is below $cn^{-7/3}$ if $\eta$ is small, depending on $c$ and $\epsilon$. The share of singletons becomes
$$
\frac{D_1-2\eta m}{m-\eta m}\to\frac{p_1-2\eta}{1-\eta}=p_1-\frac{\eta(2-p_1)}{1-\eta}\ne p_1.
$$
So the supremum in the theorem stays above a positive constant with probability at least $1/3$ for large $n$, and does not tend to zero in probability. $\square$

So **one bin is worth about $n^{-3}$ of loss**, and the Borel law belongs to fits that are optimal in all but a vanishing share of the bins.

### 8.5 Fine grids

There is $D$ such that, as $n\to\infty$, the theorem holds with the supremum over all $G\ge Dn^2$ and all partitions minimizing $L$ among those with knots in $\{0,1/G,\dots,1\}$.

*Proof.* The draft's common comparator bounds $nL$ by one variable of mean $O(T)$ for all $G\ge4T$, so (3.1) holds uniformly. Its lower count bound covers these minimizers if $D$ is at least the constant $D_0$ of that theorem. For the contact step use the quantitative version in 8.4: the
admissible $x$ form an interval of length $\kappa/(n^2H_0)\ge\kappa/(3n^2)$, which contains a grid point if $D\ge3/\kappa=216$. So take $D=\max(216,D_0)$. The interval lies in the window once $2\kappa/n<\delta$, that is, from some $n$ on that does not depend on $G$. The gain is strict, so Lemma 3 holds for grid minimizers. $\square$

This does not cover coarser grids. The proof really uses a knot within $O(n^{-2})$ of the crossing.

## 9. What the proof uses about $f$

| Property of $1/2+x$ | Where | What is needed instead |
|---|---|---|
| $f\ge1/2$ | (3.1) | A bound on $\int(u')^2dy=n\int(H-f)^2/f$, uniform over the minimizers |
| $nL_*=O_P(T)$ | (3.1) | Same |
| $\bar f_2>\bar f_1$ when a bin is split | Lemma 1 | A definite sign of $\bar f_2-\bar f_1$. Either sign works. |
| $m\ge cT^2$ | Conclusion | A lower bound that dominates the errors |
| Exact value $w/2$, $f\le3/2$ | 8.4, 8.5 only | Two-sided bounds on $\lvert\bar f_2-\bar f_1\rvert/w$ and $f$ |

(I1), (I4) and sections 5 to 7 live in the time $nF(x)$ and do not see $f$.

**Criterion.** Let $f\in L^2$ be a density on a compact interval, positive almost everywhere. Suppose finitely many breakpoints (turning points, jumps) cut the interval into pieces on each of which $f$ is continuous and strictly monotone. Suppose there is a deterministic $1\le\mathcal E_n\le n^{1-\epsilon}$ such that for the minimizers
$$
\sup_P n\int\frac{(H-f)^2}f=O_P(\mathcal E_n),\qquad \inf_Pm(P)\ge c\sqrt{n\mathcal E_n}\ \text{ with probability tending to one}.
$$
Then the theorem of section 1 holds for $f$. Minimizers exist by the closure argument of [step-counts.md](step-counts.md), section 1, which uses only a compact interval and $f\in L^2$.

*Proof.* In Lemma 2 use $\lceil\mathcal E_n\rceil+1$ roots. The bound becomes $C_\Lambda r\sqrt{n\mathcal E_n}$. In (7.2) replace $T$ by $\mathcal E_n$ and $T^2$ by $\sqrt{n\mathcal E_n}$. With $b=(\log n)^8$ the bad blocks cost $b^4\mathcal E_n=o(\sqrt{n\mathcal E_n})$.
In Lemma 1 the gain at a contact is $2z(\bar f_2-\bar f_1)-z^2w/(ab)$. If the bin lies between breakpoints, take $z$ small with the sign of $\bar f_2-\bar f_1$, that is, move right of the contact where $f$ increases and left where it decreases.
At most finitely many bins contain a breakpoint. A block covered by such a bin has no knot and is not active, so each such bin affects at most two active blocks, at a cost of $Cb$ ranks each. $\square$

**Application to piecewise $C^1$ densities.** Let $f$ be a density on a compact interval such that

- the interval is a union of finitely many closed pieces, on each of which $f$ (with one-sided values at the ends) is $C^1$;
- $\inf f>0$;
- $f$ has finitely many turning points and is constant on no interval, so it is strictly monotone between finitely many breakpoints.

Then the first condition holds with $\mathcal E_n=n^{1/3}=T$. *Proof.* Take as comparison histogram $\lceil T\rceil$ equal bins **on each piece, with knots at the jumps**. With $g$ pieces of lengths $w_j$, the bias part of $nL$ is at most
$C\|f'\|_\infty^2\,n\sum_jw_j^3T^{-2}\le CT$, where $f'$ is taken within pieces. The noise part has mean at most $\sum_G F(G)/|G|\le g\lceil T\rceil\|f\|_\infty$. So $nL_*=O_P(T)$, and $n\int(H-f)^2/f\le nL/\inf f$. $\square$

Knots at the jumps matter: in a histogram with $T$ equal bins, the one bin over a jump can alone give $nL$ of order $n/T=T^2$.

The second condition is then $m\ge cn^{2/3}$ with probability tending to one, for all minimizers. **For these densities the Borel law follows from this lower count bound.** The bound is the subject of
[general-densities.md](general-densities.md), Theorem 1, and is an assumption here.

**Not covered by the criterion:** infinitely many turning points, and densities with both sloping and constant pieces, because a contact on a constant piece gains nothing.

## 10. The five points to check

| Point | Outcome |
|---|---|
| 1. Tube estimate | Correct. Leaves have length $\ge1$, so the radius $r\ge1$ is never below one jump. High-energy leaves have length below 2. The fixed-$n$ version is in Lean. No factor $\log n$ is lost over depths. |
| 2. Closure class | Correct. Forced contact is only used on windows without observations, where both conventions agree. The covering bin cannot be empty, and its split is in the class. |
| 3. Exceptional ranks | Correct. Disjoint windows, one observation each. Levels come from a deterministic list of polynomial size. |
| 4. Renewal | Correct. The bound for every prefix removes both the edge bias and the dependence on the number of returns. The failure probability beats $\sqrt n$. |
| 5. Summation | Correct. "At most three contributions" is right. The upper count bound is not needed. |

Two wordings in the sketch were tightened. The level comparison must allow a rank whose knot is in the block while $t_i$ is just outside, and conversely (Lemma 3). And
the leftmost knot of a rank must itself be placed in the block, for which monotonicity of $B$ suffices.

**What the theorem does not say.** Nothing on $\kappa$, the variance or a CLT, nothing for a pilot in place of $f$, and nothing for a fit whose loss exceeds the minimum by order $n^{-7/3}$ or more.
An approximate solver is covered only if its total excess loss is below that.

## 11. Numerical checks

One thread, linear density, the solver of [count-law.md](count-law.md) (a heuristic optimizer). Scripts are in the track's scratch folder.

*Identities, exact arithmetic.* First-return probabilities equal $e^{-k}k^{k-1}/k!$ for $k\le60$. The split identity (2.1) holds on 500 random rational cases. The insertion bounds in (3.3) are attained and not exceeded in 20,000 trials.
The limiting share with more than ten observations is $0.24551$.

*Fits.*

| Quantity | $n=10^3$, 200 fits | $n=10^4$, 25 fits | Limit |
|---|---:|---:|---:|
| Contacts strictly inside a bin and a gap (Lemma 1) | 0 | 0 | 0 |
| Height decreases | 0 | 0 | 0 |
| Share with 1, 2 observations | 0.353, 0.129 | 0.342, 0.132 | 0.368, 0.135 |
| Share of neighbours (1,1) | 0.136 | 0.124 | 0.135 |
| Same, product of the shares | 0.125 | 0.117 | 0.135 |
| Mean $\lvert nF(G)-1\rvert$ for singletons | 0.025 | 0.014 | 0 |
| Share of bins with $\lvert nF(G)-\#G\rvert>1/4$ | 0.216 | 0.191 | 0 |
| Mean $n^3\times$ cost of merging neighbours (1,1) | 0.94 | 0.83 | order 1 |
| Tube time$/(T^2r)$, $r=1,2,4,8$ | 1.31, 1.29, 1.21, 0.96 | 1.29, 1.30, 1.31, 1.23 | bounded |

*Level replacement.* For $n=10^4$ and blocks of length 20, $|S_I\triangle R_{I,\theta}|$ summed over active good blocks is $0.17$ of their ranks for $\delta=1/4$ and $0.08$ for $\delta=1/10$.
The blocks used in the proof are far longer than any feasible sample allows, so this tests the mechanism and not the rate.

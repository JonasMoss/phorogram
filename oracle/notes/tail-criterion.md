# When is the count of order $n^{2/3}$, and when is it $\kappa I(f)n^{2/3}$?

Track I of the [count plan](count-plan.md). Unimodal densities on the line.

**Status.** Refereed by another agent and found correct ([report](../reviews/tail-criterion-referee.md)). The repairs made afterwards (list in [section 10](#10-what-is-proved-assumed-open)) were reread by the same referee and found correct. Not formalized.
The proofs lean on these refereed notes:
[G] = [general-densities.md](general-densities.md), [O] = [tail-order-criterion.md](tail-order-criterion.md), [H] = [heavy-tail-counts.md](heavy-tail-counts.md), [L] = [limit-theorem.md](limit-theorem.md).

## 1. Answers

Let $f$ be unimodal with mode $x_0$: increasing before, decreasing after. $f$ may be unbounded at $x_0$, have jumps, flat pieces, or vanish outside an interval.
A *side* is $(-\infty,x_0)$ or $(x_0,\infty)$. For $x$ with $f(x)>0$ let
$$
h_n(x)=\sup\Bigl\{h>0:\ n\,h\,\bigl(\operatorname{osc}_{(x-h,x+h)}f\bigr)^2\le f(x)\Bigr\},\qquad
\rho_n=\min\Bigl\{nf,\sqrt{nf/h_n}\Bigr\},\qquad \Psi_n=\int\rho_n\,dx ,
$$
with the oscillation taken inside the side of $x$. $h_n(x)$ is the distance over which $n$ observations cannot tell $f$ from a constant.
With $\nu=nfh_n$ the expected number of observations on that stretch, $\Psi_n=n\,\mathbb E\min\{1,\nu(X)^{-1/2}\}$: **a stretch with $\nu$ observations costs $\sqrt\nu$ bins.**

| Question | Answer | Where |
|---|---|---|
| Order $n^{2/3}$ | $\mathbb E\,m^+=O(n^{2/3})\iff\sup_nn^{-2/3}\Psi_n<\infty$ | Theorem 1 |
| Limit $\kappa I(f)$ | $\iff n^{-2/3}\Psi_n\to4^{1/6}I(f)<\infty$ | Theorem 2 |
| Does the order imply the limit? | **No.** Staircase with plateau masses $j^{-3/2}$ | Proposition 3 |
| Is (T) necessary for the limit? | **No**, strictly stronger. Plateau masses $(j\log j)^{-3/2}$ | Proposition 4 |
| (T) in one line | $J(f)=\int f(x)^{2/3}\lvert x-x_0\rvert^{-1/3}dx<\infty$ | Proposition 5 |
| When is $I(f)<\infty$ alone enough? | Convex tails, or $\lvert(x-x_0)f'\rvert\ge cf$ in the tails. Then order, limit, (T) and $I(f)<\infty$ all coincide | Proposition 6 |
| Log-concave | (T) always, $\mathbb E\,m^+\le C_*n^{2/3}$ with one constant for all of them | Proposition 7 |

$c,C$ are absolute positive constants that may change from line to line.

**Theorem 1 (order).** For every unimodal density and $n\ge2$
$$
c\,\Psi_n-C\,n^{2/3}\ \le\ \mathbb E\,m^+\ \le\ C\,\Psi_n .
$$
If $f$ is monotone on its support, $Cn^{2/3}$ improves to $C\sqrt n$. If $f$ is strictly monotone on both sides within $\{f>0\}$, the lower bound holds for $m^-$ too. Consequently
$$
\mathbb E\,m^+=O(n^{2/3})\iff m^+=O_P(n^{2/3})\iff\sup_nn^{-2/3}\Psi_n<\infty .
$$

**Theorem 2 (limit).** For every unimodal $f$ the following are equivalent:

* (a) $n^{-2/3}\Psi_n\to4^{1/6}I(f)<\infty$,
* (b) $I(f)<\infty$ and $m^+/n^{2/3}\to\kappa I(f)$ in probability,
* (c) $I(f)<\infty$ and $m^\pm/n^{2/3}\to\kappa I(f)$ almost surely and in $L^p$ for every $p<\infty$,
* (d) $\displaystyle\lim_{R\to\infty}\limsup_{n\to\infty}\,n^{-2/3}\int_{A_R^c}\rho_n\,dx=0$, where $A_R=\{|x-x_0|\le R\}$ if $f$ is bounded and $A_R=\{\frac1R\le|x-x_0|\le R\}$ if not.

Without any of them, still $\liminf m^-/n^{2/3}\ge\kappa I(f)$ almost surely, also if $I(f)=\infty$. So a failing limit always means *too many* bins.

So nothing about the optimizer is left in the criterion. *The count tends to $\kappa I(f)$ exactly when the deterministic functional tends to its own pointwise limit.* (T) is a sufficient condition for this.

## 2. The functional

**Lemma 1 (pointwise limit).** Where $f>0$ is differentiable, $n^{-2/3}\rho_n\to(2f|f'|)^{1/3}=4^{1/6}(f|f'|)^{1/3}$. On every $A_R$ this holds in $L^1$. Hence always
$\liminf n^{-2/3}\Psi_n\ge4^{1/6}I(f)$, and (a) $\iff$ (d).

*Proof.* If $f'(x)\ne0$ then $h_n\to0$, since the oscillation over $(x-h,x+h)$ is bounded below for $h\ge h_1$. It is $2h|f'|+o(h)$, so $4nh_n^3f'^2\to f$ and
$\sqrt{nf/h_n}\sim(nf)^{1/2}(4nf'^2/f)^{1/6}$. If $f'(x)=0$, then for each $\varepsilon$ the oscillation is at most $2\varepsilon h$ for small $h$, so $\limsup n^{-2/3}\rho_n\le(2f\varepsilon)^{1/3}$.

*Domination on $A_R$.* $f$ is bounded there. Let $c_0=1/(4R)$. If $h_n\ge c_0$ then $\rho_n\le\sqrt{nf/c_0}$. If not, take $h\downarrow h_n(x)$. The oscillation is at most $2hM(x)$ with $M$ the maximal function of the finite measure $|df|$ near $A_R$. So
$h_n^3\ge f/(4nM^2)$ and $n^{-2/3}\rho_n\le4^{1/6}(fM)^{1/3}$. $M$ is in weak $L^1$, so $M^{1/3}$ is integrable on the bounded set $A_R$. Dominated convergence gives the $L^1$ claim, and Fatou the lower bound.

(d) $\Rightarrow$ (a): for some $R$ the outer part is at most 1 in the limit, so $I(f)<\infty$ by Fatou. Then let $R\to\infty$. (a) $\Rightarrow$ (d): subtract. $\square$

**Lemma 2 (comparison with [O]).** Take any interval $T$ in a side as root and bisect it in probability. Call a dyadic cell $J$ with $\lambda_J=nP(J)$ *bad* if $\lambda_J>1$ and $\sqrt{\lambda_J}\operatorname{osc}_J\log f>1$, with oscillation $\infty$ for the cell at the outer end of the side, if $T$ reaches it. For outer parts $T$ these are the charged cells of [O], and in general we write
$\sum_{\rm bad}\sqrt{\lambda_J}=\sqrt n\,B(n^{-1/2})$, with $B$ depending on $T$. Then
$$
\sqrt n\,B(n^{-1/2})\le8.8\int_T\rho_n ,\qquad \int_T\rho_n\le8.1\bigl(\sqrt{\lambda_T}+(\sqrt2-1)\sqrt n\,B(n^{-1/2})\bigr).
$$

*Proof.* Let $f$ decrease on $T$. A window that leaves $T$ only has a larger oscillation, so $T$ may end anywhere.

*First bound.* Let $J$ be bad, $\lambda=\lambda_J$, $\delta=1/(2\sqrt\lambda)\le\frac12$, $x\in J$. On one side of $x$ in $J$, $\log f$ changes by at least $\delta$. To the left $f\ge f(x)$, so that part has length at most $\lambda/(nf(x))$. To the right, up to the first place where $f\le e^{-\delta}f(x)$, the length is at most $e^{1/2}\lambda/(nf(x))$.
So for $h>1.65\lambda/(nf)$ the oscillation is at least $0.78\,\delta f(x)$, and $nh\operatorname{osc}^2\le f$ forces $h\le6.6\,\lambda/(nf)$. Hence $\nu(x)\le6.6\,\lambda_J$ for every bad $J\ni x$. With $dz=nf\,dx$
$$
\sum_{\rm bad}\sqrt{\lambda_J}=\int\sum_{J\ni x\ \rm bad}\lambda_J^{-1/2}\,dz\le\int\frac{\max(1,\nu/6.6)^{-1/2}}{1-2^{-1/2}}\,dz\le8.8\int\rho_n\,dx .
$$
*Second bound.* Let $J$ be a leaf. If $\lambda_J\le1$ use $\rho_n\le nf$. If not, $\sup f\le e^{1/\sqrt\lambda}\inf f$ on $J$, so the oscillation $V$ satisfies $V\le1.72\inf f/\sqrt\lambda$. For $x$ at distance $d$ from $\partial J$ take $h=d/3$: $nhV^2\le n|J|\inf f\cdot\frac{0.99\inf f}{\lambda}\le f(x)$.
So $h_n\ge d/3$ and $\int_J\rho_n\le2\int_0^{|J|/2}\sqrt{3en\inf_J f/s}\,ds\le8.1\sqrt{\lambda_J}$. The leaf sum of $\sqrt{\lambda_J}$ is $\sqrt{\lambda_T}+(\sqrt2-1)\sum_{\rm bad}\sqrt{\lambda_J}$. $\square$

**So this criterion and the one in [O] agree, up to absolute constants.** I had derived $\Psi_n$ separately (cutting each level shell greedily where $n|J|\operatorname{osc}^2$ exceeds $\sup f$) before reading [O]. New here are the integral form, the pointwise limit, absolute constants, and the absence of strictness, positivity and $H^1$.

**Lemma 3 (shells).** On a side let $S_k=\{2^{-k-1}M<f\le2^{-k}M\}$, $k\in\mathbb Z$, $p_k=P(S_k)$, $\lambda_k=np_k$, with $M$ the supremum of $f$ **on that side** if finite and $M=1$ if not. Then
$$
c\min(\lambda_k,\sqrt{\lambda_k})\le\int_{S_k}\rho_n\le C\min(\lambda_k,\lambda_k^{2/3}).
$$
For an interval $S$ with $\sup_Sf=\varphi\le e\inf_Sf$, variation $V$ and $\lambda=nP(S)$:
$\displaystyle\int_S\rho_n\le C\bigl(\sqrt\lambda+n^{2/3}|S|^{2/3}(\varphi V)^{1/3}\bigr)$.

*Proof.* *Lower.* If $h>|S_k|$, the window of $x\in S_k$ covers $S_k$ from end to end, so its oscillation is at least $\frac12 2^{-k}M\ge\frac12f(x)$ (for the top shell because it contains values close to $M$), and $nh\operatorname{osc}^2\le f$ gives $h\le4/(nf)$. So $\nu\le\max(2\lambda_k,4)$.
*Upper.* Cut $S$ greedily into $N$ intervals with $n|J|V_J^2\le\varphi$. By Hölder, applied to the closed intervals, $N-1\le(n/\varphi)^{1/3}\sum(|J|V_J^2)^{1/3}\le(n|S|V^2/\varphi)^{1/3}$. As in Lemma 2 each contributes at most $C\sqrt{\lambda_J}$ and $\sum\sqrt{\lambda_J}\le\sqrt{N\lambda}$. $\square$

## 3. Proof of Theorem 1

**Upper bound.** On a leaf $J$ of Lemma 2 with $\lambda_J>4$ the near-minimizers have at most $Y_J$ bins with first observation in $J$, $\|Y_J\|_{12}\le C\sqrt{\lambda_J}$ ([O], section 2, a comparison with one bin between the first and last knot in $J$; only $nwV^2/a\le C$ and $f\ge ca$ are used).
On other leaves count observations. Summing over both sides
$$
\Bigl\|\sup_Hm\Bigr\|_2\le C\Bigl(\sqrt n+\sum_{\rm sides}\sqrt n\,B(n^{-1/2})\Bigr)\le C\,\Psi_n . \tag{1}
$$
The last step uses Lemma 2 and, with $\Lambda$ the mass parameter of a side, $\int_{\rm side}\rho_n\ge c\min(\Lambda,\sqrt\Lambda)$. Indeed, to the outside of $x$ the density falls below $f(x)/2$ within distance $2\Lambda/(nf(x))$, so $\nu\le\max(4,2\Lambda)$. One side has $\Lambda\ge n/2$, so $\Psi_n\ge c\sqrt n$. This also covers the Poisson fluctuations of small leaves.

**Lower bound, $f$ decreasing on $(x_0,\infty)$, zero before.** Sections 3 to 5 of [O] give for each selected bad cell an event of probability at least $c$, on which the cell receives $c\sqrt{\lambda_J}$ robust crossings (or, at the last levels, one separate bin). Discarded cells cost $C\sqrt n$. Four changes:

1. *No strictness for $m^+$.* [O] uses strict monotonicity only to show that two robust crossings lie in different bins. Let $H$ have $m^+$ occupied bins and $L(H)<L_*+\tau$. If one bin had two such crossings, then the line $A-P_n$ would pass continuously through zero between them. **A knot at that zero does not change $H$ as a function**, since both parts have the old height. Both parts are occupied, so the count could be raised to $m^++1$ at the same loss, which is impossible for small $\tau$.
   The anchors of [O], section 4 need only the log drop of the bad neighbour. Jumps are harmless: a quiet cell is cut into $M_0$ pieces, one of which has interior variation at most $1/M_0$ of the total.
2. *Bins reaching below $x_0$.* Let $[l,r)$ have $l<x_0$ and contain a midpoint $x$ at which [O] cuts, with no knot near $x$. (Selected cells keep a distance from the ends of the root, so $x_0$ is not near $x$ either.) Move the left end and cut in **one** step: replace $[l,r)$ by $[x_0,x)$ and $[x,r)$.
   Let $p,\hat p$ be the probability and the empirical mass of $[l,r)$, which are those of $[x_0,r)$. A bin of length $w$ contributes $\hat p(\hat p-2p)/w$ to $L$, up to a term that does not depend on the bins. On the guard event $\hat p\le2p$, so shortening $[l,r)$ to $[x_0,r)$ does not raise $L$, however small the gain.
   Now both parts lie in the support, the test of [O] applies to $[x_0,r)$, and the cut at $x$ gains at least $\frac14\min(x-x_0,r-x)\,d^2$. For a fixed sample this is bounded below over all $r$ that are not near $x$. So $[l,r)$ does not occur in near-minimizers.
3. *Expectation for the sample.* Restrict to levels where the local window has probability at most $\frac14$. The rest costs $C\sqrt n$. Given the window, the outward guards for the remaining points fail with probability at most $\varepsilon_0$ if they start outside a longer quiet stretch. So each event has probability at least $c$ for the sample, and one adds expectations. Cells of one class modulo $L$ are disjoint, as in [O], section 6.
4. *Constants.* None depends on $f$, only on $\lambda$ and $n$.

So $\mathbb E\,m^+\ge c\sqrt nB(n^{-1/2})-C\sqrt n\ge c\Psi_n-C\sqrt n$. If $f$ is strictly decreasing on its support, item 1 is replaced by the strict gain of [O], and the bound holds for $m^-$.

**Lower bound, two sides.** Only bins across the mode are new. They could join a region of the right side with a region on the left where $f$ is lower.

*Fixed outer part.* Fix $R$ such that $f$ is not constant on $(x_0,R)$, or $(-R,x_0)$ for the left. Choose $x_0<p<q<R$ such that $f$ is not constant on $(p,q)$. If a bin contains $(x_0,R)$, cut $[p,q]$ out of it into $k$ equal bins. By (2) of [G] this changes $L$ by at most
$$
\sum_{\text{new }B\subset[p,q]}\int_B(f-\bar f_B)^2-\min_c\int_p^q(f-c)^2+C_{k,p,q,R}\,\sup|P_n-F|^2 .
$$
$f$ is bounded on $[p,q]$. So for large $k$ the first two terms give a fixed negative number, whatever $f$ is elsewhere, and the last is $O_P(1/n)$. So with probability $1-O(e^{-c_fn})$ no near-minimizer has such a bin. All bins that reach beyond $R$ stay on the right side, and for the bins with first observation beyond $R$
$$
\mathbb E\,m^+_{>R}\ge c\int_{x>R}\rho_n\,dx-C\sqrt n\qquad(n\ge n_0(f,R)). \tag{2}
$$

*Uniform version.* Let $T=C_1\log n$. If $T>n$ then $\Psi_n\le n\le C$ and there is nothing to prove. Otherwise let $s_0$ be the largest level with $nP(f\ge s_0)\ge T$, $M_0=\{f\ge s_0\}$, $U=\{f>s_0/4\}$. With probability $1-O(n^{-1})$ all intervals $B$ satisfy $|n(P_n-P)(B)|\le C(\sqrt{nP(B)\log n}+\log n)$. On this event let a bin $B\supseteq M_0$ have height $H_0$.

* $H_0>s_0/2$. Otherwise cut out $M_0$, enlarged by neighbouring parts of $B$ shorter than $\log n/(ns_0)$. Its average is still at least $0.9s_0$ for large $C_1$, so by (2) of [G] the gain is at least $cs_0T/n$, against a cost of at most $C\,s_0\log n/n$ for the two remaining parts and a small fraction of the gain for its own noise.
* So the average of $f$ over $B$ is at least $0.45s_0$. Suppose the part $O$ of $B$ to the right of $U$ has $ns_0|O|\ge C_2\log n$. There $f\le s_0/4$, so the rest of $B$ has average $\mu\ge0.45s_0$, and a cut at the end of $U$ separates averages that differ by at least $0.4\mu$, with errors at most a small multiple of $\mu$. By the split identity this gains.

So to the right of $U$ such a $B$ stays within $E=[u,u+C_2\log n/(ns_0))$, with $u$ the right end of $U$. This interval is deterministic and holds at most $C\log n$ expected observations. The left side is symmetric. **The root for the lower bound is the part of the side beyond $U\cup E$.** A bin that contains the mode but not $M_0$ has one end in $M_0$, say on the left. Up to the first cut of a right cell outside $U$ all its values are at least as large as those beyond, and the test of [O], which averages in probability, applies unchanged.
The proof above therefore works on both roots. The lost part of $\Psi_n$ is at most
$$
C\log n+C\sqrt n+C\sum_{\rm sides}\bigl(nP(\tfrac{s_0}4<f\le s_0)\bigr)^{2/3} \tag{3}
$$
by Lemma 3. This is at most $Cn^{2/3}$, and $o(n^{2/3})$ if $f$ is unbounded at $x_0$, because then $s_0\to\infty$.

**In probability.** If $\Psi_{n}/n^{2/3}\to\infty$ along a subsequence, then there $\mathbb E\,m^+\ge c\Psi_n$, and (1) and the Paley–Zygmund inequality give $\Pr(m^+\ge c\Psi_n)\ge c$. So $m^+/n^{2/3}$ is not tight. $\square$

*Remark.* I expect $c\Psi_n\le\mathbb E\,m^+$ for all unimodal $f$ and $n$, without a subtracted term. Not proved.

## 4. Proof of Theorem 2

(a) $\iff$ (d) is Lemma 1.

**The local limit on $A_R$.** Let $m_{A_R}$ count the bins with first observation in $A_R$. *For every unimodal $f$ and every $R$, uniformly over near-minimizers $H$ on the whole line,*
$$
n^{-2/3}m_{A_R}(H)\longrightarrow\kappa I_{A_R}(f)\qquad\text{almost surely and in every }L^p. \tag{4}
$$
[L] states this under (T) for the whole line. **But sections 2 to 6 of [L] are local, so they apply on $A_R$ even where (T) fails outside.** What they use:

* $A_R$ consists of one or two bounded intervals on which $f$ is bounded and of bounded variation. Take them as the pieces $S_k$ of [L], and $G$ compact in the interior of $A_R$, with $I_{A_R\setminus G}$ small.
* *Lemma 1 there* (short bins at $G$) cuts a fixed interval near $G$ out of a bin and uses only $\sup|P_n-F|$ elsewhere.
* *Lemma 2* (energy) compares fits between two knots of $H$ in one component of a neighbourhood of $G$. Changing the fit there changes nothing outside.
* *Lemmas 3 and 4* concern curves with bounded energy on that neighbourhood. *Proposition 5* replaces the fit between two knots near a point of $G$. *Corollary 6* combines them.
* *Lemma 7* is used only for the finitely many intervals of $A_R\setminus V_h$. For an interval inside $A_R$ its proof needs one or two pieces, so the sum in (T) is finite. It also gives $\Pr(m_{A_R}>Cn^{2/3})\le Cn^{-q}$ for every $q$, hence the $L^p$ bound.
* *Section 6, upper bound:* $m_{A_R}\le S_{V_h}+C_h+m_{A_R\setminus V_h}$. *Lower bound:* a bin that meets $G$ has length at most $3h$, so for small $h$ its first observation lies in $A_R$.
* The tolerances are chosen for countably many lists of intervals, here with $R\in\mathbb N$ added.

If $I_{A_R}(f)=0$, as for every step density, there is no good set $G$. Then Lemma 7 of [L] on $A_R$ alone gives the limit 0.

(4) and $R\to\infty$ give $\liminf m^-/n^{2/3}\ge\kappa I(f)$ almost surely.

**(d) $\Rightarrow$ (c).** By Lemma 1 $I(f)<\infty$. Split bins by their first observation and use (4) on $A_R$. Outside $A_R$ let $Y$ be the sum of the envelopes $Y_J$ for the roots that make up $A_R^c$, and of the observations on small leaves. Before conditioning $\mathbb EY\le C\int_{A_R^c}\rho_n+C\sqrt n$, and
$Y-\mathbb EY$ has $p$-th norm at most $C_p\sqrt n$ for every $p$ (independent terms, count-almost-sure.md, A1, and (1.1) of [L]). So $\Pr(Y>\mathbb EY+\varepsilon n^{2/3})\le C_{p,\varepsilon}n^{1/2-p/6}$ for the sample, which is summable for $p\ge12$. Almost surely
$$
\limsup_n\sup_H\Bigl|\frac{m(H)}{n^{2/3}}-\kappa I(f)\Bigr|\le C\limsup_nn^{-2/3}\int_{A_R^c}\rho_n+\kappa I_{A_R^c}(f)\qquad(R\in\mathbb N).
$$
Let $R\to\infty$. The same envelopes bound $m^+/n^{2/3}$ in every $L^p$, so convergence holds there too.

**(c) $\Rightarrow$ (b)** is clear.

**(b) $\Rightarrow$ (d).** Suppose (d) fails. Then there is $\delta>0$ such that for every $R$ and infinitely many $n$, $\int_{A_R^c}\rho_n\ge\delta n^{2/3}$. By (2) far out, and by (3) with an error $o(n^{2/3})$ near a pole, the count $m_{\rm out}$ outside $A_R$ of a fit with $m^+$ bins has
$$
\mathbb E\,m_{\rm out}\ge c\,\Psi_{\rm out}-o(n^{2/3}),\qquad \|m_{\rm out}\|_2\le C(\Psi_{\rm out}+\sqrt n),\qquad \Psi_{\rm out}=\int_{A_R^c}\rho_n\ge\delta n^{2/3}.
$$
By Paley–Zygmund $\Pr(m_{\rm out}\ge c\,\delta n^{2/3})\ge c$ for infinitely many $n$. On $A_R$ every near-minimizer has $m\ge(\kappa I_{A_R}-\varepsilon)n^{2/3}$ with probability tending to one, by (4). So $m^+\ge(\kappa I_{A_R}-\varepsilon+c\delta)n^{2/3}$ with probability at least $c/2$, infinitely often.
Here $c$ and $\delta$ do not depend on $R$. For large $R$ and small $\varepsilon$ this contradicts (b). $\square$

## 5. Order without the limit

**Proposition 3.** Let $f$ be the smooth, strictly decreasing staircase of [G], Proposition 4, with $a=3/2$: plateaus $A_j$ of mass $p_j\asymp j^{-3/2}$ at height about $2^{-j}$. Then $I(f)<\infty$ and
$\mathbb E\,m^\pm\asymp n^{2/3}$, but for some $c_1>0$
$$
\liminf_n\frac{m^-}{n^{2/3}}\ \ge\ \kappa I(f)+c_1\qquad\text{almost surely.}
$$
So $\sup_n\mathbb E\,m^+/n^{2/3}<\infty$ does **not** imply the limit $\kappa I(f)$. This settles the question left open in [L].

*Proof.* The order is in [O], section 7 (refereed). For the shift use the plateaus $j\ge Bn^{2/3}$ with $B$ large. Each has $np_j\le C B^{-3/2}$ expected observations, together they have $n\sum_{j\ge Bn^{2/3}}p_j\asymp n^{2/3}$.
The argument of [H], section 2, applies since $f(4x)\le0.6f(x)$ far out and the mass of $(x,7x)$ is $O(p_j)$ ([heavy-tail-referee.md](../reviews/heavy-tail-referee.md), remark B). It forces a knot near a positive fraction of centers at constant spacing in $nF$, hence at least $c\,n^{2/3}$ occupied bins there. The failure probability is summable: with guards truncated at $A\log n$ and $A$ large it is at most $n^{-2}$ also after conditioning, since there are at least $n^{1/2}$ centers.
Bins from the start of the support, or from below it, that reach this region contain a fixed interval on which $f$ is not constant. They are excluded up to probability $O(e^{-c_fn})$, as for (2).
This region leaves every fixed interval. On $[0,R]$ the count is at least $(\kappa I_{[0,R]}-\varepsilon)n^{2/3}$ for all large $n$, almost surely, by (4). At most one bin meets both regions. With $R$ large and $\varepsilon$ small, $c_1=c/2$ works. $\square$

* *The excess can dominate.* With drop widths $\eta2^{-j}$ and plateau slopes scaled by $\eta$, $I(f)\to0$ as $\eta\to0$, while $c_1$ stays fixed. So $m^\pm\le C\,I(f)n^{2/3}$ fails for every $C$ within densities of order $n^{2/3}$.
* *Step version.* An exact step density with these plateaus has $I(f)=0$, yet $\liminf m^-/n^{2/3}>0$ almost surely and $\mathbb E\,m^+\asymp n^{2/3}$.
* *Heuristic.* Shells with $j\asymp n^{2/3}$ hold $O(1)$ observations and look the same for all $n$ after rescaling $j$. So $m/n^{2/3}$ should converge, to $\kappa I(f)$ plus a constant.

**Which masses decide.** Let $N(\varepsilon)=\#\{k:p_k\ge\varepsilon\}$ over the level shells of both sides. For *plateau* densities, in the sense $\int_{S_k}\rho_n\le C\min(\lambda_k,\sqrt{\lambda_k})$ plus terms $n^{2/3}b_k$ with $\sum b_k<\infty$,
$$
\text{order }n^{2/3}\iff N(\varepsilon)=O(\varepsilon^{-2/3}),\qquad \text{limit }\kappa I(f)\iff N(\varepsilon)=o(\varepsilon^{-2/3})\quad(\varepsilon\to0).
$$
For **every** unimodal $f$ both conditions are necessary.

*Proof.* Necessary: by Lemma 3 every shell with $\lambda_k\ge1$ has $\int_{S_k}\rho_n\ge c$. So $N(1/n)\le C\Psi_n$, which settles the order. For the limit, shells that do not meet $A_R$ number at most $C\int_{A_R^c}\rho_n$ among those with $p_k\ge1/n$. At most four shells meet both $A_R$ and its complement, and those inside $A_R$ have $p_k\le C_R2^{-k}$, so only $O_R(\log n)$ of them count.
Sufficient: if $N(\varepsilon)\le\gamma\varepsilon^{-2/3}$ for $\varepsilon\le\varepsilon_0$, sum over dyadic classes of $\lambda_k$: $\sum_{\lambda_k\ge1}\sqrt{\lambda_k}\le C\gamma n^{2/3}+O(\sqrt n)$ and $\sum_{\lambda_k<1}\lambda_k\le C\gamma n^{2/3}$. $\square$

**Not sufficient in general.** Take $p_k\asymp k^{-3/2}$ and divide the fall of $f$ on $S_k$ into $2^k$ equal steps, smoothed so that $\sum_kI_{S_k}<\infty$. Then $I(f)<\infty$ and $N(\varepsilon)=O(\varepsilon^{-2/3})$. For $k\ge C\log n$ the steps are invisible, $\int_{S_k}\rho_n\asymp\min(\lambda_k,\lambda_k^{2/3})$, and
$\Psi_n\asymp n^{2/3}\log n$. The step density with one plateau per shell can be given exactly the same shell masses, and has order $n^{2/3}$. (Take both unsmoothed, then $I(f)=0$ for both.) **So no condition on $I(f)$ and the shell masses alone decides the order.** The criterion must look at $f$ inside the shells at scale $n$.

## 6. Condition (T)

**Proposition 4.** For unimodal $f$ (T) implies (d). The converse fails, also for smooth, strictly decreasing $f$.

*Proof.* By Proposition 5 and Lemma 3, $n^{-2/3}\int_{S_k}\rho_n\le Cp_k^{2/3}$, which is summable, so dominated convergence for the sum over $k$ gives (a). For the converse take the staircase of [G], Proposition 4, with $|A_j|=2^j(j\log(j+1))^{-3/2}$.
Then $\sum p_j^{2/3}\asymp\sum1/(j\log j)=\infty$, so (T) fails by Proposition 5. But $N(\varepsilon)\asymp\varepsilon^{-2/3}/\log(1/\varepsilon)=o(\varepsilon^{-2/3})$. By the second part of Lemma 3 the drops and the plateau slopes add $n^{2/3}b_j$ with summable $b_j$. So (d) holds, and $m^\pm/n^{2/3}\to\kappa I(f)$ almost surely and in every $L^p$ by Theorem 2. $\square$

**Proposition 5 (what (T) means).** For unimodal $f$ the following are equivalent:
$$
\text{(T)},\qquad \sum_{\rm sides}\sum_kp_k^{2/3}<\infty,\qquad J(f)=\int f(x)^{2/3}\,|x-x_0|^{-1/3}\,dx<\infty .
$$
Moreover $I(f)\le C\,J(f)$ and $\mathbb E\,m^+\le C\,J(f)\,n^{2/3}$ for every $n$. The condition holds if $\mathbb E\bigl|\log|X-x_0|\bigr|^q<\infty$ for some $q>\frac12$.

*Proof.* Let $x_0=0$ and consider the right side, $D_j=(2^{j-1},2^j]$, $w_j=2^jf(2^j)$.

* *(T) $\Rightarrow$ shells.* Let $S$ be a piece of (T) with $\sigma=\sup_Sf$. Then $P(S_k\cap S)\le|S|\min(\sigma,2^{-k}M)$, and this is zero unless $2^{-k}M<2\sigma$. The sum over $k$ of the powers $\frac23$ is geometric, at most $C(|S|\sigma)^{2/3}$. Use $(\sum a_i)^{2/3}\le\sum a_i^{2/3}$.
* *Shells $\Rightarrow J$.* $J$ is comparable to $\sum_jw_j^{2/3}$ by monotonicity, and $w_j\le2P(D_j)\le2\sum_kP(S_k\cap D_j)$. For fixed $k$ let $S_k$ have length $\ell$. The $D_j$ with $2^j\le\ell$ contribute $C\sum_j(2^j2^{-k}M)^{2/3}\le Cp_k^{2/3}$. Of the $D_j$ with $2^j>\ell$ at most three meet $S_k$. They contribute $3p_k^{2/3}$.
* *$J\Rightarrow$ (T).* Use the pieces $(2^j,2^{j+1}]$, for which $w=2^jf(2^j)$ at most (variation and supremum are at most $f(2^j)$).

The bounds on $I$ and $\mathbb E\,m^+$ are those of [G], Theorems 2 and 3, for these pieces. The moment condition is Hölder with $\omega=(1+|\log|x||)^q$: $J\le(\int f\omega)^{2/3}(\int\omega^{-2}dx/|x|)^{1/3}$. $\square$

For the tail $1/(x\log^px)$ the moment condition gives $p>\frac32$, which is sharp.

## 7. Classes where the answer is simple

**Proposition 6 (finite $I(f)$ is enough).** Let $f$ be unimodal. Suppose far out on each side, and near $x_0$ if $f$ is unbounded there, one of these holds:

* (i) $|(x-x_0)f'(x)|\ge c_f\,f(x)$ almost everywhere, or
* (ii) $f$ is convex.

Then the following are equivalent: $I(f)<\infty$, (T), $\mathbb E\,m^+=O(n^{2/3})$, and $m^\pm/n^{2/3}\to\kappa I(f)$ almost surely and in every $L^p$ with a finite limit. If they fail, $m^-/n^{2/3}\to\infty$ almost surely.

*Proof.* (T) gives the order and the limit. $I(f)=\infty$ gives divergence by the last line of Theorem 2. It remains to show $I(f)<\infty\Rightarrow$ (T). Middle parts are bounded with bounded support and contribute a finite amount to $\sum p_k^{2/3}$.

(i) Pointwise $(f|f'|)^{1/3}\ge c_f^{1/3}f^{2/3}|x-x_0|^{-1/3}$, so $J<\infty$ there.

(ii) Let $\varphi=2^{-k}M$ be the top level of $S_k$ and $s$ the slope $|f'|$ at its lower end. By convexity $|f'|\ge s$ on $S_k$ and $|f'|\le s$ on $S_{k+1}$, where $f$ falls from $\varphi/2$ to $\varphi/4$. So $|S_{k+1}|\ge\varphi/(4s)$ and $p_{k+1}\ge\varphi^2/(16s)$. Hence
$$
I_{S_k}\ge|S_k|\Bigl(\frac{\varphi s}2\Bigr)^{1/3}\ge\frac{p_k}{(32\,p_{k+1})^{1/3}} .
$$
If $p_{k+1}\le8p_k$, then $p_k^{2/3}\le6.4\,I_{S_k}$. If not, $p_k^{2/3}\le\frac14p_{k+1}^{2/3}$. Summing over $|k|\le K$ and absorbing, with $p_{K+1}$ bounded, gives $\sum p_k^{2/3}<\infty$. $\square$

*Quantitative form.* If $f$ is decreasing and convex on $(x_0,\infty)$ and zero before, then $\sum_kp_k^{2/3}\le8.6\,I(f)$, so $\mathbb E\,m^+\le C\,I(f)\,n^{2/3}$ for **every** $n$. The same absorption gives
$\Psi_n\asymp\sum_k\min(\lambda_k,\lambda_k^{2/3})$.

**Proposition 7 (log-concave).** Every log-concave density satisfies (T), with $\sum p_k^{2/3}\le5.5$ over both sides. So $\mathbb E\,m^+\le C_*n^{2/3}$ with one constant for all log-concave densities and all $n$, and $m^\pm/n^{2/3}\to\kappa I(f)$ almost surely and in every $L^p$, with $I(f)\le C_*$.

*Proof.* On each side $-\log f$ is convex and increasing, so the shell lengths $\ell_k$ decrease in $k$, $k\ge0$. Hence $p_k\le2^{-k}M\ell_0\le2^{1-k}p_0$, and $\sum_k(2^{1-k}p_0)^{2/3}\le4.3\,p_0^{2/3}$. The two values of $p_0$ add up to at most 1, so both sides give at most $4.3\cdot2^{1/3}\le5.5$. $\square$

**Other classes.**

| Class (unimodal) | Is $I(f)<\infty$ enough? | Reason |
|---|---|---|
| Bounded, bounded support | Not needed, all is automatic | One piece in (T) |
| Unbounded at the mode, bounded support | No in general. Yes if convex near the mode or under (i) | Reflected staircase: heights $2^j$, widths $2^{-j}j^{-a}$ give the same order of $\Psi_n$ |
| Power tails, $\Pr(\lvert X\rvert>x)=O(x^{-\delta})$ and bounded | Automatic | $J<\infty$ |
| Regularly varying tail, index $-\alpha$, $\alpha>1$ | Automatic | $J<\infty$ far out |
| Regularly varying, index $-1$, with $xf'/f\to-1$ | Yes | (i) |
| Regularly varying, index $-1$ | **No** | below |
| Bounded, bounded support, not unimodal | No | [G], end of section 7 |

*Index $-1$.* Let $f_0(x)=1/(x\log^ax)$ far out, $1<a<\frac32$, and let $f$ follow $f_0$ in steps of relative height $1/k$ on the $k$-th shell, smoothed by very steep drops and very small slopes. Then $f/f_0\to1$, so $f$ is regularly varying, and $I(f)<\infty$. Since $f(4x)\le0.6f(x)$ far out, the argument of Proposition 3 gives at least $c\,n^{1/a}\gg n^{2/3}$ bins.
With $f_0=1/(x(\log x\log\log x)^{3/2})$ and $\log k$ steps on the $k$-th shell the limit $\kappa I(f)$ holds although (T) fails. (Shells with $\lambda_k\le\log^3k$ contribute $n^{2/3}O(\log\log n/\log n)$, the others $n^{2/3}O(1/\log n)$, the sparse ones $n^{2/3}O(1/\log n)$.) So regular variation alone gives neither equivalence.

## 8. $m^-$ against $m^+$

* If $f$ is strictly monotone on both sides, both have the order $\Psi_n$, up to the subtracted term in Theorem 1.
* If $f$ has flat pieces, they can differ. Let $f$ be the exact step density with plateau masses $\asymp j^{-a}$, $a>2$, and heights $2^{-j}$. Then
$$
\mathbb E\,m^-\asymp n^{1/a},\qquad \mathbb E\,m^+\asymp n^{1/2}.
$$

  *$m^-$, upper bound.* Two neighbouring bins inside one plateau have $D=0$ in the split identity, so merging them does not raise the loss. Hence some near-minimizers have at most **one occupied bin inside each plateau** ([step-counts.md](step-counts.md)). Knots are not limited in this way: two knots inside a plateau are common, when the bins next to them cross the jumps.
  Every other bin that meets the first $k$ plateaus contains one of their $k+1$ end points. So $m^-\le2k+1$ plus the number of observations beyond. Take $k=n^{1/a}$.
  *$m^-$, lower bound.* [H], section 2, on the plateaus $j\ge Bn^{1/a}$, as in Proposition 3.
  *$m^+$, upper bound.* Theorem 1 with $\Psi_n\le C\sum_j\min(\lambda_j,\sqrt{\lambda_j})\le C_f\sqrt n$. *Lower bound.* Lemma 4.
* I do not have the exact order of $\mathbb E\,m^-$ for densities with many small steps.

**Lemma 4 (one flat piece).** Let $f$ be **any** density on $\mathbb R$ that equals a constant $\varphi>0$ on some interval. Then $\mathbb E\,m^+\ge c_f\sqrt n$ for all $n\ge1$.

*Proof.* Since $m^+\ge1$, let $n$ be large. Let $f=\varphi$ on $(\alpha,\beta)$, and $\epsilon>0$ so small that $W=[\alpha+3\epsilon,\alpha+3\epsilon+2d]\subset(\alpha,\beta-3\epsilon)$ for some $d>0$ with $2\varphi d\le\frac14$. Let $\Delta=P_n-F$. $C_f$ depends on $f,\epsilon,d$, not on $\gamma\in(0,1)$.

*Event.* The crossing lemma is that of the [draft](../note/count-growth.tex). On the first half $W_1$ of $W$ require its event, for the centered count from the left end of $W$. On the second half require a return, so that the centered count of $W$ is at most $\gamma\sqrt n/4$. Outside $W$ require $\sqrt n|\Delta|\le\gamma$.
This has probability at least $c_{f,\gamma}>0$. For the part in $W$ this holds in the Poisson model by independent increments, and for the sample since the binomial and Poisson weights of the count of $W$ are comparable near the mean.
Given the points in $W$, the others are iid with density proportional to $f$ outside $W$, and their number differs from its mean by at most $\gamma\sqrt n/4$. By Donsker's theorem their empirical process stays in a tube of size $\gamma/4$ with probability bounded below.

*Start and end.* Let $H$ be a near-minimizer with $m^+$ occupied bins. If $H$ has a knot in $[\alpha+\epsilon,\alpha+2\epsilon]$, let $p$ be this knot. If not, let $p=\alpha+2\epsilon$. Then $p$ lies in a bin $[l,r)$ with height $H_0$ and $p-l\ge\epsilon$. Choose $q\in[\beta-2\epsilon,\beta-\epsilon]$ in the same way from the right.
Replace $H$ on $[p,q)$ by one bin, and keep the remaining parts of the bins at $p$ and $q$ as separate bins. On a remaining part $B'$ of a bounded bin both fits are constant, so its loss changes by $\Delta(B')^2/|B'|-|B'|(H_0-\bar f_{B'})^2$. (An unbounded bin is empty and nothing changes.) The bias on $[p,q)$ is zero. All new parts have length at least $\epsilon$ and ends outside $W$. So
$$
\int_p^q(H-\varphi)^2+(p-l)\bigl(H_0-\bar f_{[l,p)}\bigr)^2\le\frac{C_f\gamma^2}n+\tau ,
$$
the second term only if $p$ is not a knot. Below $\tau\le\gamma^2/n$.

*Offset.* Let $A$ be the CDF of $H$ and $v=\sqrt n(A-F)$. If $p$ is a knot, $|v(p)|\le\gamma$. If not and $p-l\le4/\varphi$, then $v(p)=\sqrt n\Delta(l)+\sqrt n(p-l)(H_0-\bar f_{[l,p)})$ gives $|v(p)|\le C_f\gamma$ by the display.
If $p-l>4/\varphi$, then $\bar f_{[l,p)}\le\varphi/4$, so $H_0\le\varphi/2$ for large $n$. If $l=-\infty$, then $H_0=0$. In both cases $(\min(r,q)-p)\varphi^2/4\le C_f\gamma^2/n$. As $q-p\ge\epsilon$ is fixed, $r$ is a knot in $(p,p+\epsilon)$ for large $n$. Use $r$ in place of $p$. In all cases a point $p'\le\alpha+3\epsilon$ has $|v(p')|\le C_f\gamma$, and
$\int_{p'}^q(v')^2dx\le C_f\gamma^2$. So $|v|\le C_f\gamma$ on $W$.

*Crossings.* On $W_1$, with time and height rescaled to unit length and variance, the curve $v-\sqrt n\Delta(\min W)$ has size and energy at most $C_f\gamma$. For small $\gamma$ the crossing lemma gives at least $c_f\sqrt n$ robust crossings in $W_1$.
By section 3, item 1, which uses no property of $f$, they lie in different bins of $H$. $\square$

## 9. Numerical check

Dynamic program from right to left with knots at observations (either side), jumps, and one extra point per gap for the linear shells. So these are not exact oracles, and counts are slightly low. Shell $k$ has height $2^{-k}$ and mass proportional to $(k+1)^{-a}$, 8000 shells.
*Flat*: exact plateaus, zero-cost knots added to get $m^+$. *Linear*: $f$ falls linearly from $2^{-k}$ to $2^{-k-1}$. $\Psi_n$ is replaced by the greedy block sum of Lemma 3. 60, 60, 25, 8 samples, relative standard error at most 3%, for flat shells with $a=3$ up to 9%.

| | | $n=100$ | 300 | 1000 | 3000 |
|---|---|---:|---:|---:|---:|
| $m^+/\Psi_n$ | flat, $a=1.2$ | 0.77 | 0.78 | 0.78 | 0.79 |
| | flat, $a=1.5$ | 0.78 | 0.82 | 0.83 | 0.82 |
| | flat, $a=3$ | 0.97 | 1.02 | 1.09 | 1.15 |
| | linear, $a=1.2$ | 0.73 | 0.72 | 0.68 | 0.65 |
| | linear, $a=1.5$ | 0.68 | 0.65 | 0.61 | 0.57 |
| | linear, $a=3$ | 0.59 | 0.50 | 0.41 | 0.35 |
| $m^+/n^{2/3}$ | flat, $a=1.5$ | 1.68 | 1.89 | 2.02 | 2.04 |
| of which shells $k\ge10$ | flat, $a=1.5$ | 0.74 | 0.99 | 1.25 | 1.42 |

* $m^+$ runs from 15 to 823 over the table, the ratio to $\Psi_n$ from 0.35 to 1.15. The falling values for linear shells are at least partly caused by the restricted knots: at $a=3$, $n=1000$ the ratio is 0.40, 0.42, 0.46, 0.51 with 0, 1, 3, 8 extra points per gap. I have not run this to convergence.
* *Proposition 3.* The flat case $a=1.5$ has $I(f)=0$, and still $m^+/n^{2/3}\approx2$. At $n=3000$, 70% of it comes from beyond the tenth plateau. The referee's smooth staircase gives 1.60, 1.61, 1.63 for its restricted program ([tail-order-referee.md](../reviews/tail-order-referee.md)).
  For linear drops of width $0.01\cdot2^{-j}$, $j\ge1$, $I(f)=0.0116$. With the rough value $\kappa\approx0.6$ this makes $\kappa I(f)$ about $0.007$.
* *Lemma 2.* Checked on 24 step densities and sample sizes up to 30000. Both inequalities hold, with a factor 4 to 10 to spare.

## 10. What is proved, assumed, open

**Proved here, from refereed inputs:** Lemmas 1 to 4, Theorems 1 and 2, Propositions 3 to 7. Condition (S) of [G] is no longer needed.

**Quoted.** The leaf envelopes and the local event of [O], sections 2 to 5. The local limit of [L], sections 2 to 6. The sparse-tail argument of [H], section 2.

**Heuristic.** The existence of a limit of $m/n^{2/3}$ in Proposition 3.

**Open.**

1. $c\Psi_n\le\mathbb E\,m^+$ without a subtracted term.
2. Densities with infinitely many modes. For the order the upper bound extends to every partition into cells of small relative variation. The anchors in the lower bound use monotonicity.
3. The order of $\mathbb E\,m^-$ for many small steps.

**Repairs after the first referee report, reread since.** New arguments:

1. Section 8, Lemma 4, and with it $\mathbb E\,m^+\asymp\sqrt n$ for $a>2$. The report sketches this for a plateau at the start of the support. Here nothing is assumed outside the flat piece, so very long bins need the extra case $p-l>4/\varphi$.
2. Section 4, (4): why [L] applies on $A_R$. With it (S) is dropped, and the almost sure and $L^p$ statements in Theorem 2 and Propositions 3, 4, 6, 7 are new.
3. Section 3, item 2: move and cut in one step.
4. Section 3, before (2): a fixed interval is cut out, in place of an argument about total loss.
5. Section 8, the bound $m^-\le2k+1$ by occupied bins. The earlier claim about knots was false.

Smaller changes: any interval as root in Lemma 2, the form of (1), small $n$ and the deterministic set $E$ in the uniform version, equal shell masses in section 5, the constant 5.5 in Proposition 7.

**Attacks tried.** (1) "Finite $I(f)$ and $N(\varepsilon)=O(\varepsilon^{-2/3})$ suffice" looked right for a while. The staircase with $2^k$ steps refutes it. (2) Comparing averages by length instead of probability fails for bins that cross the mode, because a long flat part on the other side dilutes the difference.
The test of [O] averages in probability and avoids this. (3) For a bin that extends far on both sides of the mode, the noise at the largest scale can exceed the gain of any single cut. This is why Theorem 1 subtracts $Cn^{2/3}$ and uses a level $s_0$ with $\log n$ observations above it.

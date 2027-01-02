# Charging the first exceptional descendant in a signed CART subtree

*Computer-assisted paper argument for four specified contact laws, subject to review. The conditional probability inputs are those of [the contact calculation](cart-contact-sign.md).*

Start afresh at each of the [four restored contact states](cart-positive.md). Keep the full inherited history. Follow the signed two-test tree with the nonpositive stop and pay the bias at lengths at most $d=0.67$. Allow enough cuts to reach this stopping length. The following are lower bounds on the conditional expected score in raw units and as a fraction of incoming bias $b=\ell^3/12$. The cut count is the worst-case sufficient horizon from this node, computed from $\ell(3/4)^n\le d$.

| Path | Cuts | Mean at least | Fraction at least |
|---:|---:|---:|---:|
| 4 | 5 | 0.903724 | 0.998132 |
| 29 | 3 | 0.153775 | 0.999999 |
| 69 | 3 | 0.171969 | 0.999307 |
| 1346 | 2 | 0.110209 | 0.999999 |

These [four calculations](../sim/cart/gate/subtree.csv) cover neither the distribution of incoming states nor the cost of discarding walls. A branch in the original eight-cut test may have fewer cuts left than required here. In particular the first row originally had two.

## 1. Which losses to count

Use [the notation and local bounds for positive winners](cart-positive.md#3-one-strip-estimate-covers-either-sign). Write $Y(x)=W(x)+x(\ell-x)/2$ in the original incoming coordinates. A descendant $I=[a,a+k]$ uses $Y_I=Y-\operatorname{chord}_I(Y)$. The endpoint values of $Y$ are nonnegative at every visited interval. They start at zero and a continuing cut has positive height above the current chord. In particular $Y_I\le Y$.

At a nonforced node let $m,v$ be the maxima of the signed contrast and its negative on its middle half. Call the node exceptional when
$$
 v\le\max(m,\tau_k),\qquad \tau_k=\sqrt{k^3/12}/4.
$$
Outside this event the local payment is the full bias on a stop or the full bias gain on a split. These amounts telescope to the incoming bias when all tips are forced or stopped.

At depths zero and one keep the previous local shortfall bounds, continuing on a positive split even if exceptional. For depths two and later charge the **entire bias** at the first exceptional node on each branch and ignore its descendants. All omitted payments are nonnegative. These charged intervals are pairwise disjoint up to endpoints, including when they arise at different depths. The expected shortfall divided by $b$ is bounded by the first two local allowances plus the expected sum of $(k/\ell)^3$ over the charged intervals.

## 2. One strip per search start

For the original ceiling $U$, use the [same roof cells](../sim/cart/gate/positive.py) with $W\le u_J$ and $z_J\ge u_J+\max_J x(\ell-x)/2$. Put
$$
 Z=\max_J z_J,\qquad h=9\ell/16,\qquad
 B=\max(2Z/\sqrt3,h^2/\sqrt{768}).
$$
At depth at least two, $k\le h$. On the search, the local radius lies between $\sqrt{3k}/4$ and $\sqrt{k}/2$. Thus $m\le 4Z/\sqrt{3k}$, and an exception forces $Y\ge Y_I\ge-B$ throughout the search. On any whole cell there, $W$ is confined to a fixed strip of width at most $z_J+B$.

Group the search starts $x=a+k/4$ into buckets $[s,s+\delta)$ starting at $d/4$ and ending once $s\ge\ell-3d/4$, with $\delta=1/25$. At most one charged search can start in a bucket since its length is $k/2>d/2>\delta$. Let $K$ be its node length, or zero if absent. Then
$$
 K\le H=\min(h,4(s+\delta),4(\ell-s)/3).
$$
For $d\le u<H$, the event $K>u$ forces the strip on the deterministic interval $[\alpha,\beta]=[s+\delta,s+u/2]$. This inclusion needs no conditioning on the selected cut locations.

## 3. Entrance factors and summation

The program checks $U(x)\le p\min(x,\ell-x)$ for $p=0$ or $1/4$. On every interval between wall edges it exhibits a convex wall below the tent at both ends. Relax the exterior pieces to the two lines of slope $p$ in inward coordinates. For an exterior duration $t$ the limiting entrance density at ordinate $y$ is
$$
 f_t(y)=2(pt-y)_+\phi_t(y)/t
 \le \sqrt{2/\pi}\,(p\sqrt{t}+e^{-1/2})/t
 \le \sqrt{2/\pi}\,c/t,\qquad c=0.61+1.5p.
$$
Here $\phi_t$ is the centered Gaussian density of variance $t$. The first inequality uses $\sup_r |r|e^{-r^2/2}=e^{-1/2}$ and the second uses $\ell\le9/4$. At both strip endpoints the allowed ordinates have width at most $Z+B$ since $-B\le Y\le Z$. Restricting the two densities accordingly bounds each $L^2$ norm by the displayed supremum times $\sqrt{Z+B}$. As in the [contact argument](cart-contact.md), compare at positive pin gaps before taking the entrance limits. The strip and endpoint restrictions are at fixed interior times.

Apply the killed Brownian operator norm on the whole cells and the free contraction on any remaining gaps. With incoming contact mass lower bound $D_-$, this yields
$$
 \Pr(K>u)\le
 \frac{2c^2(Z+B)}{\pi D_-\alpha(\ell-\beta)}
 \exp\left(-\sum_{J\subseteq[\alpha,\beta]}
             \frac{\pi^2 |J|}{2(z_J+B)^2}\right).
$$
For 32 equal steps $u_0=d,\ldots,u_{32}=H$, upper bound $E K^3$ by
$$
 u_1^3\Pr(K>d)+\sum_{i=1}^{31}(u_{i+1}^3-u_i^3)\Pr(K>u_i).
$$
This uses $K=0$ or $K>d$. Sum over buckets and divide by $\ell^3$.

[The rational calculation](../sim/cart/gate/subtree.py) uses $1.15471$ and $0.0361$ for the two upper coefficients in $B$, rounds each cell exponent down at scale $10^{14}$ and uses prefix sums. For total exponent $x$ it uses $n=\min(35,\lfloor x\rfloor)$, $y=\min(1,x-n)$ and the upper bound $2.71^{-n}/(1+y+y^2/2)$ on $e^{-x}$. Round each weighted probability up at the same scale. Add $3/4$ of the parent exception probability and the child loss divided by $b$ from [the previous calculation](../sim/cart/gate/positive.csv). The resulting loss bound uses no probability estimate for how often these incoming envelopes occur.

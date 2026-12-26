# A shorter renewal word by moving one cell

**Paper argument, no Lean proof.** See the [AI referee report](../reviews/intermediate-transfer.md) for the proof and its dependencies. I get the following improvement conditional on the crossing and tube inputs in [GP](grid-phase.md) §§5–6, and using [RF](renewal-fifth.md). For the same positive increasing linear density, every fixed $\gamma>0$ and deterministic
$$
n^{3/2+\gamma}\le G=o(n^2)
$$
I obtain $m_G^-\ge c_f n^{4/15}G^{1/5}$ with probability tending to one. The matching mean upper bound is [normal grid count](normal-grid-count.md), Corollary 3. Use [renewal transfer](renewal-transfer.md) above $n^{1.99}$. Below it put
$$
h=(n^2/G)^{1/5},\quad H=h^2,\quad \nu=n/G=h^5/n,\quad
M=\lceil h^{2+2e}\rceil,\quad b=\lceil h^{4+6e}\rceil .
$$
Choose $0<e<1/20$ so $b^{5/2}/n$ decays polynomially. This is possible since $n^{.002}\le h\le n^{.1-\gamma/5}$. Constants can depend on $f$. Work inside a fixed central interval of $x$, say $[1/4,3/4]$.

## 1. A word test

Take $M$ independent Borel gaps, and any deterministic $z\asymp h^{-5}$ in a fixed compact multiple of this scale. In the following test slopes $\alpha$ are **physical cell widths per observation**, rational with denominator dividing the edge rank length $k$. A knot is a selected return. Write $c_i$ for the midpoint rank of edge $i$. Fix constants $C$ large and $c>0$ small depending only on $f$. With probability at least $0.7$ all of the following hold.

* The rank span is below $h^{4+5e}$. The index bands $[M/50,M/25]$ and $[24M/25,49M/50]$ each include a gap exceeding $h^{3+e}$. Every interval of rank length $C H$ contains $o(M)$ returns (one can take $O(h\log^2 n)$).
* Every chain on a contiguous subword of at least $0.85M$ gaps with $0<\alpha_i\le C/\nu$ and
$$
0<\alpha_i-\alpha_{i+1}\le C h^{-5}(k_i+k_{i+1}),\qquad
|\alpha_i-\alpha_j-z(c_j-c_i)|\le C/H
\quad(k_i,k_j\ge H)
\tag{1}
$$
has at least $c_0M/h$ edges if no interior return at distance $r$ from its edge's left end admits an integer $a$ with
$$
0<a-\alpha_i r<\min(2,c h^{-5}r(k_i-r)).
\tag{2}
$$
The first bullet follows by Borel tails, truncation and the exponential tail of the count in a rank interval of length $CH$ on scale $h$ (the first gap exceeding $CH$ ends the count, union over starts).

### Local phase bound

Use RF (7) with the present $H$ and tolerance $D_0/H$ in place of $3/H$, for any fixed $D_0$. Its exceptional set can be enlarged by $H^{-2}$ and still occupy at most $0.02$ of **every** circle interval of length $L\asymp h^{-1+e}$. Here and below this assertion holds for sufficiently large $n$.

Indeed use RF's dyadic rational exclusions with radii $(D_0+1)/H+2/(qD)$ and $Q_D=\eta h(D/H)^{1/4}$. The number of centers per denominator meeting the interval after widening is $O(qL+1)$ since $q\le h$ and $D\ge h$. Summing lengths divided by $L$ costs
$$
O_{D_0}\left(\sum_D (Q_D^2/H+Q_D/D)+
\sum_D(Q_D/(HL)+\log(2h)/(DL))\right)
=O_{D_0}(\eta^2+\eta)+o(1).
$$
Take $\eta$ small and then RF's $B$ large. For the short-index exceptional sum use threshold $(B+D_0+2)/h$ in the test on $lV$, $l\le h$, absorbing the net enlargement. Its average on that interval is bounded by
$C_B\sum_{l\le h} l^{-1/2}h^{-1}(1+1/(lL))=o(1)$.
Markov suffices. As in RF the exceptional set before enlargement has $O(H)$ components.

A Borel gap has a uniform component over consecutive integers in $[h^{4+e},2h^{4+e}]$ of mass at least $c h^{-2-e/2}$. In $r_0=\lceil h^{2+e}\rceil$ steps one occurs except with probability $\exp(-c h^{e/2})$. Conditional on component indicators and all other steps, one such uniform step moves the phase by a translate of an equally spaced mesh of step $z$ on an arc of length $\asymp h^{-1+e}$. The discrepancy cost over the enlarged set is $O(H/h^{4+e})$. As in renewal-transfer §1a the conditional bad chance is below $0.04$. Apply the bounded martingale difference inequality along classes modulo $r_0$ and take a union over those classes and an $H^{-2}$ net. Since $M/r_0\gtrsim h^e$, with probability tending to one at most $0.1M$ returns have bad phase $U-zT_l$ for **every** tilt $U$.

### Chain exclusion

Choose a large distance constant $A$. At a return at least $AH$ from both ends, if $k>C_1 h^3$ then the width in (2) before capping exceeds two, for $C_1$ fixed large independently of $A\ge2$. Otherwise (1) puts its slope within $D_0/H$ of $U-zt$ at rank $t$, by anchoring $U=\alpha_j+zc_j$ at any one long edge $k_j\ge H$. Here $D_0$ depends only on $C,C_1$ and the upper multiple for $z$. Choose $A$ after $B$ so $cA(A-1)>3B$. A slope satisfying RF (7) gives a hit of (2) within the next $\lfloor H\rfloor$ ranks and $O(h)$ gaps with probability bounded below, by exactly the translated test and second moment in RF §4.

For clarity, a usable return for a fixed chain requires the distances and either the long-edge shortcut or the two slope tests in RF (7). No empirical condition enters the stopping rule. With probability at least $0.97$, fewer than $0.1M$ returns have more than $C_4 h$ neighbors within $2AH$, by RF §5. Thus for $m\le c_0 M/h$ edges at most $0.1M$ noncrowded returns are within $AH$ of a knot, for $c_0$ small. At least $M/2$ returns are usable after also deleting bad phases and the discarded ends.

Apply RF (4) to the entire word at $JH$ for large fixed $J$, by Markov losing probability at most $0.03$. RF (5) uses only the first inequality of (1), with a constant factor. There are polynomially many initial edges since the rank span is bounded and the first slope is bounded. Apply RF's bridge argument to a fresh process from each deterministic start index, without specifying the number of returns to the last knot. The bound for realizing a surviving chain **with at least $M/2$ usable returns** is its return weight times $\exp(-c_5M/h)$. RF (6) summed over starts and $m\le c_0M/h$ costs at most
$n^{C'}\exp((M/h)(C''/\sqrt J+C'''c_0(1+\log J)))$.
Take $J$ large then $c_0$ small. This proves the word test. One may define its indicator using only the two bullets, a finite enumeration for each word.

## 2. Uniform local sampling with a fitted affine clock

Work in $y=nF(x)$ and write $P=nA(x)$ for the fitted cumulative count. The merge condition bounds adjacent height differences by $s$ times the sum of bin widths and heights are nondecreasing. With probability tending to one all central heights are bounded above and away from zero, by monotonicity and $L^2$ consistency. Also, uniformly on the central interval,
$$
|H_{\rm fit}-f|\le C n^{-2/9}\log n.
$$
Indeed a deviation $d$ persists with at least half its size on one side for length $\gtrsim d$ for small $d$, so $d^3\lesssim L_{\rm risk}=O_P(n^{-2/3})$. In particular on any block of length $b$ in $y$ the oscillation of $P-y$ is $o(\sqrt b)$.

All central bounds can be used on $[1/5,4/5]$ as well. Take deterministic blocks of length $b$, discarding partial boundary blocks. By [BL](borel-law.md) §4 and the uniform Poisson oscillation bound, blocks meeting a downcrossing number
$O_P(n^{2/3}\sqrt{\log n/b})$. GP §5 supplies $\gtrsim n^{2/3}$ central downcrossings with high probability. The following simultaneous estimates explain how to count them.

For each block consider all deterministic affine clocks in $y$ with nominal rank times $t_i=v+\lambda i$, $0\le i\le n$, $|\lambda-1|\le C n^{-2/9}\log n$, $|v|\le 3n$, on a mesh $n^{-5}$ in both parameters. Set $\rho=C_f b^2/n$, large enough for the errors below. Call a rank a nominal return when $N(t_i)=i$. For each clock also allow a test parameter $z\asymp h^{-5}$ on a mesh $n^{-5}$. The following hold with high probability simultaneously, including over all subintervals of rank indices whose nominal times lie in the block (allow a unit padding).

1. The number of nominal returns in any interval of $l$ ranks is $O(\sqrt l\log^2 n)$. The same holds for indices with $|N(t_i-5\rho)-i|\le 2$. Indeed in the unconditioned Poisson process each specified hit after a previous one has conditional probability at most $C/\sqrt{\Delta i}$ by the Poisson mass bound. Summing ordered factorial moments gives $\mathbb E\binom{X}{r}\le(C\sqrt l)^r$ (include a first factor using distance from the interval start plus one). This gives an exponential tail on scale $\sqrt l$.
2. Only $O(\log n)$ indices per clock and block can have an observation within $5\rho$ of $t_i$ **and** either a nominal return or an actual crossing of rank $i$ within that window. In the latter clause the crossing must be a point where $N=P=i$. With high probability every such window contains at most a fixed number $D$ of observations by a polynomial union and the polynomial decay of $\rho$. Apply item 1 with $D$ in place of 2. A possible index must satisfy $|N(t_i-5\rho)-i|\le D$. This is predictable before reading the window, and conditionally a hit has chance at most $10\rho$. The windows are disjoint. Stopping after $C\sqrt b\log^2 n$ eligible trials and using a binomial tail proves the assertion since $\rho\sqrt b\log^2 n=o(1)$.
3. Group nominal gaps into disjoint words of $M$ starting from the first return in any such interval. Among $q$ complete words at least $0.7q-C\sqrt{q\log n}$ pass the test in §1. To see this, condition on the count at the first trial time. For the increments change the Poisson rate from one to $1/\lambda$. The squared likelihood ratio has expectation $\exp(O(b(\lambda-1)^2))=O(1)$ under the changed law. Under that law the skeleton has unit-mean Poisson increments, so extend it beyond the block and apply Hoeffding to all deterministic prefixes after the first zero, as in GP §6. Cauchy–Schwarz transfers failure probabilities back with a square root loss. All three estimates allow arbitrarily high polynomial confidence, paying for all choices and conditioning on $N(n)=n$.

### Ends of blocks and dirty indices

On any single bin segment inside the block, rank times are affine in $x$, hence within $2\rho$ in $y$ of one of the clocks, by bounded curvature of $F$, the central height bound and mesh rounding. Every crossing except the $O(\log n)$ contaminated indices is a nominal return. A bin meeting a block boundary contributes only $O(h^{3/2}\log^2 n+\log n)$ crossings in that block. Indeed if its count exceeds $C_1 h^3$, any crossing farther than $AH$ ranks from its ends allows a strict split at the next grid point on its right unless contaminated, by the physical split calculation below. For smaller counts apply item 1 to the whole segment, and for larger counts apply it to the two end strips. Thus the at most two boundary bins per active block cost $o_P(n^{2/3})$ crossings altogether. The same estimates cover boundary bins of partial blocks. Alternatively discard the two partial blocks at a cost $O_P(b)=o_P(n^{2/3})$ by counting observations.

The complete bins inside a block form one interval. Over them heights vary by $O(b/n)$ by summing the adjacent merge inequality. Thus **one** clock covers their entire span to accuracy $2\rho$, by integrating $dP/dy=H_{\rm fit}/f$. Use the ranks between their endpoint counts. Up to the $O(\log n)$ contaminated indices the two return lists coincide, since every interior rank is attained uniquely by $P$ and an observation-free window preserves the count. Allow one extra index per end. Group the nominal gaps as in item 3. Drop words whose closed rank span contains a contaminated index from either list, including actual crossings absent from the nominal list. This costs $O(M\log n)$ gaps per active block, including incomplete words. No condition on windows at ranks absent from both lists is needed.

For a choice of test parameter common to the complete bins (specified below), at least $c n^{2/3}/M$ clean passing words remain. Indeed $M\log^{3/2}n/\sqrt b=o(1)$, so the above deletions are negligible, and multiplying the summed Hoeffding errors by $M$ costs at most
$C\sqrt{M J_{\rm act} n^{2/3}\log n}=o_P(n^{2/3})$
by Cauchy–Schwarz, where $J_{\rm act}$ counts active blocks. All tests were simultaneous before choosing the clocks or the interval endpoints.

## 3. Exact physical comparisons

In any central bin let $a_0$ be its height, $k$ its count and $\alpha=G/(na_0)$ its cell width per observation. At an uncontaminated interior crossing of offset $r$, an integer cell offset $a$ with $0<d=a-\alpha r\le2$ stays inside the bin and preserves counts because $O(\nu)=o(\rho)$. By GP §7 the exact gain is positive when
$$
d<\frac{s}{h^5 a_0^3}(r+\nu a_0d)(k-r-\nu a_0d).
$$
This proves (2) is forbidden for a small enough $c$, including the long-bin shortcut used above.

In a passing word take one gap $>h^{3+e}$ in each of the indicated end portions. There must be a knot within $CH$ ranks **on the left** of the first gap's left endpoint, allowing the endpoint itself. Otherwise the bin covering that endpoint extends through the gap since any intervening knot would itself be a return. Taking the next cell gives a strict split since $h^{-5} H h^{3+e}\to\infty$. Likewise there is a knot on the right within $CH$ of the last gap's right endpoint. The index bands and the interval count in the first bullet ensure room on both sides. Trim to these knots, retaining at least $0.85M$ gaps.

Let $a_*$ be the height of the first complete bin of the block. Set $z$ to the nearest mesh value to $s/(h^5 a_*^3)$. The adjacent comparison in (1) follows immediately from the height merge inequality and $\alpha=1/(\nu a_0)$. For the second comparison take two bins $i<j$ in the trimmed word with counts at least $H$. Move **every** knot from the right endpoint of $i$ through the left endpoint of $j$ by the same one cell, in either direction. All moved knots are crossings in the clean span and neither move changes any count. In grid indices the objective is
$\sum k^2/l-(ns/G^2)\sum k(x_{\rm left}+x_{\rm right})$.
Write $v_i=1/\alpha_i=\nu a_i$. Comparing the two moves with the optimum gives
$$
|v_j^2-v_i^2-2(ns/G^2)(c_j-c_i)|
\le C(v_i^2/l_i+v_j^2/l_j)\le C\nu^3/H .
$$
Indeed only the two outer widths change, and the coefficient of the translation in the linear term counts both interior endpoints. Divide by $v_iv_j(v_i+v_j)$ to get the slope comparison. Replacing the resulting coefficient by $z$ costs
$O(h^{-5}b^2/n+b n^{-5})=o(1/H)$
because $|a_i-a_*|=O(b/n)$ and the rank distance is $O(b)$. This establishes (1) without any approximation to total loss.

Each retained span therefore has at least $c_0M/h$ occupied bins. They have disjoint interiors with actual knots at both ends. Summing proves the claimed lower bound.

## Logarithmic sharpening

The same argument covers $G\ge n^{3/2}(\log n)^{18}$, still with $G=o(n^2)$. In the entire proof below $n^{1.99}$ take $h^e=(\log n)^2$ instead of a fixed power. Then $b^{5/2}/n=O((\log n)^{-6})$, $\rho$ still decays polynomially, and $\rho\sqrt b\log^2 n=o(1)$. The block deletion factor $M\log^{3/2}n/\sqrt b=O((\log n)^{-1/2})$ tends to zero. In the local phase test $hL\asymp(\log n)^2$, so even the $\log(2h)/(hL)$ term vanishes. The probability of missing a uniform component is $\exp(-c\log n)=o(1)$, used only as a conditional error before concentration. The martingale exponent $M/r_0\asymp(\log n)^2$ suffices for every polynomial union. The span truncation costs $O(1/\log n)$ in the single-word probability. This leaves all claims unchanged.

## Limitation

The largest error used for detecting obstructed cell moves is $O(b^2/n)$ in count time. The expected number of dirty contacts at a fixed clock is then of order at most $b^{5/2}/n$. The local rotation argument uses blocks longer than $h^4$ to handle the short-index exceptional sum even near slope zero modulo one. These two restrictions meet at $G=n^{3/2}$. [Two sampling scales](grid-four-thirds.md) now reach $G=n^{4/3}$.

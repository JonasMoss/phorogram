# Middle-half CART from one long root

*Paper argument by an AI agent, awaiting review. Brownian model only.*

Later arguments strengthen the rates for the mean and variance by [retrying after disagreements](cart-recovery.md) and by [subtracting the two supporting slopes](cart-cancel.md). A [Gaussian tilt estimate](cart-align.md) reduces the cost of the final alignment.

We can reduce the long-root question to a strict inequality on one octave. The key comparison is between a single CART tree of length $2R$ and a forest of two **independent** CART trees of length $R$. They can be coupled so that most of their cost comes from exactly matching subtrees. This avoids restarting the noise at a selected cut.

## 1. Statement and consequence for equal bins

Write $W$ for standard Brownian motion, choosing the sign for which positive chord residual adds to the signal. At $I=[a,b]$ of length $l$ set $x=a+pl$,
$$
 B_I(x)=W(x)-W(a)-p(W(b)-W(a)),\qquad
 D_I(x)=\frac{l^{3/2}}2\sqrt{p(1-p)}+
             \frac{B_I(x)}{\sqrt{lp(1-p)}}.
$$
Grow the entire tree by maximizing $|D_I|$ on $1/4\le p\le3/4$, taking the leftmost maximizer throughout. On each path let $K(I)$ be the infimum over finite prunings of the sum of
$$
 |J|^3/12+(\Delta_J W)^2/|J|
$$
over leaves $J$. Include the root noise. Set $Y_R=K([0,R])/R$ and $C(R)=E Y_R$. All these variables are measurable. Each cut is a Borel function by comparison of maxima on compact subintervals, and there are countably many finite pruning shapes. The infimum satisfies the recursion taking the smaller of the stopping cost and the sum of the two child infima.

**Claim.** There is a continuous one-periodic function $P$ such that for every $0<\alpha<1/4$,
$$
 \begin{split}
 C(R)&=P(\log_2 R)+O_\alpha(R^{-\alpha}),\\
 \|Y_R-P(\log_2 R)\|_2&=O_\alpha(R^{-\alpha/2}),\\
 |P(s+t)-P(s)|&\le C_\alpha |t|^\alpha.
 \end{split} \tag{1}
$$
A constant profile is possible. With $L=2\sqrt[3]6$, the precise question becomes
$$
 \liminf_{R\to\infty} C(R)>3/L
 \quad\Longleftrightarrow\quad
 \min_{0\le s\le1} L P(\log_2 L+s)>3.
$$
The right side **is open**. The [fresh block estimate](cart-two.md) controls $LC(L)$, only the starting term of a series of corrections at one phase.

## 2. Two facts about large nodes

Take $R$ large, $h=\log R$ (natural log), and use fields on intervals of length at most $2R+2$. Except with probability $O(R^{-10})$ we have simultaneously
$$
 |W(x)-W(y)|\le A\sqrt{h(1+|x-y|)}. \tag{2}
$$
Here and below $A$ can be enlarged by an absolute factor. Apply Gaussian tails to all pairs of integer endpoints and reflection to oscillations within unit cells, extending the field if needed. We use (2) in each experiment without conditioning a Brownian law on it.

**Pruning.** For any interval of length $l\ge1$ stop each branch when its length first reaches at most one. The lengths lie in $[1/4,1]$ and the pruning is finite by balance. Thus on (2), $K(I)\le A l h$. In particular every node of length at least $\sqrt R/3$ must split in the infimum recursion, since stopping costs at least $l^3/12$. Also $\sup_{R\ge1}E Y_R^4<\infty$. Indeed on every path the same pruning costs at most
$$
 A\int_0^R (1+\operatorname{osc}_{[x-1,x+1]}(W)^2)\,dx
$$
using an extension at the ends. Integrate the constant cost per length on each leaf and use $|J|\ge1/4$. Jensen and Brownian oscillation moments give the assertion. This bound lets us discard failures of (2) even for second moments.

**Location.** Write $m=(a+b)/2$, $d=x-m$, $s=\sqrt{1-4d^2/l^2}$. On (2) and for $l\ge\sqrt R/3$ the score is positive on the whole search window. Its maximum after multiplication by $\sqrt l/2$ is
$$
 H=\max_x \{(l^2/8)s+B_I(x)/s\}
   =l^2/8+O(\sqrt{lh}).
$$
Multiply the inequality defining $H$ by $s$. The same winners maximize $W(x)+G(x)$ where, up to an additive constant,
$$
 G(x)=-p\Delta_I W+(l^2/8)s^2-Hs,\qquad
 G'(x)=-\Delta_I W/l-d+\frac{4H}{l^2}\frac d s.
$$
As $s\ge\sqrt3/2$, integration gives $G(m+d)-G(m)\le A\sqrt{h/l}|d|-c d^2$ for an absolute $c>0$. Comparing to $m$ using (2) puts every winner within $O(h^{1/3})$ of $m$. For $|d|\le 4h$,
$$
 |G'(x)+d/2|
 \le A(\sqrt{h/l}+|d|\sqrt h/l^{3/2}+|d|^3/l^2)
 \le A\sqrt{h/l}. \tag{3}
$$
These statements hold simultaneously for arbitrary incoming intervals, including those selected from the path.

## 3. Making cuts agree exactly

For a standard two-sided Brownian motion $V$ define
$$
 F(u)=\arg\max_z\{V(z)-(z-u)^2/4\}.
$$
Use the leftmost choice. At fixed $u$ the maximum is unique almost surely, the displacement has tail $\le A\exp(-c t^3)$ at $t\ge1$, and for $0<p<1$,
$$
 \Pr(F(u+w)\ne F(u))\le A_p |w|^p. \tag{4}
$$
These are the [parabolic maximum facts](greedy-entrance-audit.md#1-a-random-monotone-map) with the [sharper jump estimate](greedy-entrance-rates.md#1-jumps-of-a-brownian-minimum-with-moving-quadratic-drift). In the latter take the fixed quadratic coefficient by reflecting and scaling Brownian motion, or take $g=1/8$ and variance rate one in its equation (2). The map is nondecreasing by adding its two optimality inequalities.

Use coordinates centered at a reference point $m_0$ where the increments within $2h$ are those of $V$. If $|m-m_0|\le e\le 1$ and $l\ge\sqrt R/3$, choose
$$
 \eta=e+A_0\sqrt h\,R^{-1/4}
$$
with $A_0$ sufficiently large. Whenever $F(-\eta)=F(\eta)$ and both lie in $[-h,h]$, this point, added to $m_0$, is the **exact** CART cut on (2). Indeed on the comparison segment (3) brackets $G'$ strictly between the two parabola derivatives. A CART winner to the left of the common maximum would be beaten by it by comparison with the lower tilt. A winner to its right is excluded by the upper tilt. All points compared are inside the search window by localization. Only the increments on the displayed neighborhood need agree. In particular, the two incoming intervals can have different chords and different values of $H$.

We use this test at centers determined by **earlier auxiliary cuts**. The fresh field $V$ in (4) is independent of the construction of that center. The actual CART center need not be independent of anything in the test.

## 4. Coupling a tree to a forest

We prove, for every $0<\alpha<1/4$,
$$
 E\left|Y_{2R}-\tfrac12(Y_R^{(1)}+Y_R^{(2)})\right|^q
   = O_\alpha(R^{-\alpha}),\qquad q=1,2, \tag{5}
$$
under a coupling in which the two $R$ variables are independent copies. We also prove
$$
 E|Y_{R+u}-Y_R|^q=O_\alpha(R^{-\alpha}),\qquad 0\le u\le1, \quad q=1,2, \tag{6}
$$
under a possibly different coupling. The estimates are uniform over real $R$ sufficiently large.

Use deterministic dyadic subdivisions as addresses in each experiment. Call the single tree A, the comparison forest or single tree B. For (5) the split of A at nominal midpoint $R$ is an extra level $-1$, with its two nominal halves paired to the two B roots at level zero. For (6) start directly at level zero with respective nominal lengths $R+u,R$. In either case pair children with the same address. Put
$$
 k=\lfloor(\log_2 R)/4\rfloor,\qquad n=2k,\qquad T=R2^{-n}\asymp\sqrt R.
$$
We compare costs at the level $n$ frontier. In each experiment the nominal midpoints at *all* split levels before $n$ are mutually separated by at least $T$, since they are distinct level $n$ grid points.

### Early levels, before $k$

Reserve a deterministic window of radius $H_0=10h^2$ about every nominal midpoint before $k$, in each experiment. Attach a fresh independent two-sided Brownian motion $V$ to each pair of nodes, and a separate one for the extra A root if present. Process ancestors first. In each reserved window lay down the increments of $V$ translated to put its origin at the midpoint of the **auxiliary** incoming interval. Split this auxiliary interval at that midpoint plus
$$
 U=\arg\max_{|z|\le h}\{V(z)-z^2/4\}.
$$
The two members of a pair use the same $U$ in their respective coordinates. An auxiliary endpoint differs from nominal by at most $(n+1)h<H_0/2$, by induction using the midpoint and the bound $|U|\le h$. Hence all needed increments are in the window. Each experiment has the correct joint law of increments on its deterministic windows. Given previous fields, the translations are fixed and the new restrictions have independent Brownian increment laws within that experiment. In particular the two B trees in (5) have independent window inputs.

For either child choice the new length is one half of the incoming length plus or minus the common $U$. At level zero the discrepancy is at most $h$ in (5) and at most one in (6). At level $k$ it is therefore at most
$$
 \delta=h2^{-k}=O(hR^{-1/4}). \tag{7}
$$
The positions of the two intervals may still differ by order one or more. This is why matching cuts directly in the original coordinates would be problematic.

### Translate interiors at level $k$

For each pair of level $k$ cells use the translation $\tau$ taking the auxiliary left endpoint in A to its counterpart in B. The nominal left endpoints correspond under $\tau$ up to $H_0$ and the right endpoints up to $H_0+1$. Remove strips of width $3H_0$ at both ends of the nominal A cell and call the remaining interior $J$. Both $J$ and $\tau J$ avoid all previously reserved windows, since earlier nominal midpoints are boundaries of level $k$ cells. The translated interiors in B are mutually disjoint.

Conditionally on the early fields, fill the rest of A with independent white noise. On each $\tau J$ use the translated increments from $J$, and fill the unused portions of B with independent white noise. Integrating the increments gives Brownian paths. Indeed the conditional law of all remaining increments within each experiment is standard white noise on its deterministic unfilled set, independent of the early fields. For B this holds jointly over its roots. The random locations of the translated interiors cause no bias because, given the early fields, they are fixed and the copied increments are on disjoint sets.

### Late levels, from $k$ to $n-1$

Continue the auxiliary construction only in A, using the Brownian increments around its auxiliary midpoints. The deterministic windows of radius $H_0$ around these later nominal midpoints all lie inside the corresponding $J$ by the spacing $T$. Conditional on the early fields, they have independent Brownian increments. At each step read the increments centered at the auxiliary midpoint and extend to a two-sided field using independent increments beyond the window. This has the law used in (4) given the earlier auxiliary construction. No actual cut is used to expose the next field.

Consider any **fixed** frontier address. Require the test of Section 3 at each step of this ancestry, with $e=0$ before $k$ and $e=\delta$ thereafter, using the corresponding fresh field. For large $R$ we have $\delta<1$. The probability of any failed test along this address is at most
$$
 A_p(n+1)\left[(\delta+A_0\sqrt h\,R^{-1/4})^p+
                         \exp(-c h^3)\right]. \tag{8}
$$
This uses the marginal conditional law at auxiliary centers and a union bound. We never condition on earlier tests having correctly captured the true CART cuts.

On (2) and success of these tests, the actual early intervals along this address agree with their respective auxiliary intervals by induction. After translation at level $k$ the two left endpoints coincide, and the right endpoints differ by at most $\delta$. Each later test puts the A cut at its auxiliary position and the B cut at exactly its translate, since the midpoint error is bounded by $\delta$ and the local increments agree. The errors of retained endpoints stay within $\delta$. All intervals used in this induction have length at least $\sqrt R/3$ by the nominal sizes and endpoint bounds.

If the last $n-k$ choices include **both** left and right, both frontier endpoints were created after translation. The A frontier interval then lies inside $J$ because its nominal endpoints are at least $T$ from the level $k$ boundaries. Its B partner is exactly its translate. The entire data increments there agree, so the two optimal costs coincide for arbitrarily deep pruning. Here the local tie rule matters. No claim about a fresh bridge inside this interval is needed.

### Average over addresses

The fraction of addresses missing at least one turn direction is $2^{1-(n-k)}$ for $k\ge1$. Thus by (8) the expected fraction $f$ of addresses discarded for either reason satisfies
$$
 E f \le 2^{1-k}+O_p\big(h^{1+p}R^{-p/4}\big). \tag{9}
$$
Here the subscript on $O_p$ denotes dependence on the fixed exponent $p$. Simultaneous success on the whole tree would be a much stronger requirement.

On (2), **even at failed addresses**, all actual frontier lengths are between $T/2$ and $2T$ for large $R$. Indeed the localization argument of Section 2 alone inductively bounds endpoint errors by $(n+1)h$ up to level $n$. Every ancestor must split and each frontier cost is $\le ATh$. Sum those costs and divide by the common nominal total length in (5), or by $R$ in (6). The resulting difference is bounded by $A h f$. Restoring the denominator $R+u$ in (6) adds at most $A h/R$. Since $f^q\le f$ for $q=1,2$, choose $4\alpha<p<1$ to absorb all logs. Off (2) use Cauchy–Schwarz and the fourth moment bound of Section 2. This proves (5) and (6).

## 5. Passing to the limit

From (5), $|C(2R)-C(R)|\le A_\alpha R^{-\alpha}$. Summing the geometric tail gives the uniform estimate in (1) for
$$
 P(s)=\lim_{j\to\infty} C(2^{j+s}).
$$
Shifting the index gives periodicity. For small $t>0$ choose $R=2^{j+s}$ between $1/(2(2^t-1))$ and $1/(2^t-1)$. Then $R(2^t-1)\le1$. Apply (6) and the two tail estimates to get $|P(s+t)-P(s)|\le A_\alpha t^\alpha$ uniformly in $s$. Periodicity and boundedness give the global bound.

Let $\sigma(R)$ be the standard deviation of $Y_R$. Centering is a contraction in $L^2$ and the two B roots in (5) are independent. Thus
$$
 \sigma(2R)\le 2^{-1/2}\sigma(R)+A_\alpha R^{-\alpha/2}.
$$
Iteration from a bounded octave gives $\sigma(R)=O_\alpha(R^{-\alpha/2})$, proving (1). In particular along any fixed geometric sequence $2^{j+s}$ the normalized optimal cost converges almost surely to $P(s)$ by Chebyshev and Borel–Cantelli, even when all roots use a common Brownian path. Continuity and compactness give the minimum in Section 1, and a fixed minimizing phase realizes the liminf.

## 6. What would certify the sign?

At $r_s=L2^{N+s}$ expand the exact identity
$$
 LP(\log_2 L+s)=LC(r_s)+L\sum_{j\ge0}
 [C(2^{j+1}r_s)-C(2^j r_s)] .
$$
If $|C(2r)-C(r)|\le B r^{-\alpha}$ throughout $r\ge L2^N$, the loss from discarding the series is at most $LB(L2^N)^{-\alpha}/(1-2^{-\alpha})$. A uniform lower bound on $LC(r_s)$ exceeding 3 by more than this amount would suffice. A bound only on the **negative** corrections suffices as well. The [explicit estimate](cart-tail.md) gives a small tail only at exceptionally large lengths.

The [phase sweep](../sim/cart/README.md#one-root-across-a-doubling-of-length) estimates the finite term. The free-refinement calculation lowers the cost on the simulated mesh. Moving the empirical winner off that mesh can change every descendant, so there is no corresponding one-sided guarantee for continuum cuts. The two quantitative tasks are to bound the negative corrections tightly and to certify a finite range of root lengths with the inherited selection constraints intact.

The [finite octave test](cart-finite.md) gives explicit interpolation costs and a convergent lower approximation at each grid point.

## Lean scope

[CartLong.lean](../lean/HaarRisk/CartLong.lean) checks the signed score transformation, the two-tilt comparison given a secant bound, contraction under matching offsets and replacement of both endpoints. For the expected cost use
$C_n(s)=LC(L2^{N+n+s})$ on $0\le s\le1$. The structure `Estimates` assumes the following consequences of (5) and (6), with $0\le r<1$ and $N$ sufficiently large.

* $|C_n(s)-C_{n+1}(s)|\le Br^n$.
* At each $n$, some positive radius gives $|C_n(s)-C_n(t)|\le Br^n$ for all closer pairs.
* $C_n(1)=C_{n+1}(0)$.

For the second bound, choose the phase radius small enough that physical lengths at that level differ by at most one. Under these hypotheses Lean proves convergence with the geometric tail, continuity, agreement of endpoint phases and equivalence of strict pointwise separation with an eventual uniform margin. Separately, `finite_certificate` takes just a geometric bound on downward changes and a finite cover with initial lower bounds. It proves a positive uniform gap if each bound beats the target plus the tail budget. The Brownian estimates, concentration and numerical premises remain outside these formal proofs.

Run from the repository root.

```sh
lake build HaarRisk.CartTwo HaarRisk.CartLong HaarRisk.CartFinite HaarRisk.CartLocal HaarRisk.CartRecovery HaarRisk.CartWindow HaarRisk.CartCancel HaarRisk.CartTilt HaarRisk.CartAlign HaarRisk.CartBranch HaarRisk.CartAnchor HaarRisk.CartGrid HaarRisk.CartSweep HaarRisk.CartPeaks HaarRisk.CartAudit HaarRisk.CartSpine HaarRisk.CartShort HaarRisk.CartGate HaarRisk.CartSigned HaarRisk.CartWedge HaarRisk.CartMidpoint HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```

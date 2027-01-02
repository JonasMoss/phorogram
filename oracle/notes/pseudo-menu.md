# A finite comparison for choosing the count

This gives a direct lower bound for the count search in [the small-budget draft](../note/pseudo-small.tex). The argument compares the histogram gains to independent normals in a single interpolation. Its error is independent of the dimension of the common grid.

## Finite inequality

Let $P_i$ be orthogonal projections of ranks $q_i\le Q$ on a common Euclidean space, $1\le n\le Q$ their number, and $G$ standard Gaussian. Suppose $\|P_i-P_j\|_{\rm HS}^2\ge D>0$ for $i\ne j$. Put $X_i=q_i-\|P_i G\|^2$ and let $z_i$ be independent standard normals independent of $G$. For every $\beta>0$,
$$
 E\max_i X_i \ge \sqrt D\,E\max_i z_i
       -40\beta^2 Q-\frac{\log n}{\beta}.
$$
Taking $\beta=Q^{-1/4}$ bounds the loss by $44\sqrt Q$ since $\log n\le4 Q^{1/4}$. The constants are deliberately loose.

## Proof

Set $V_i=\cos\theta\,X_i+\sin\theta\,\sqrt D z_i$ and $F(\theta)=E[\beta^{-1}\log\sum_i e^{\beta V_i}]$ on $[0,\pi/2]$. Write $p_i=e^{\beta V_i}/\sum_j e^{\beta V_j}$, $t=\beta\cos\theta$, $x_i=P_iG$ and $u=\sum p_i x_i$. Write
$$
\begin{aligned}
 M&=E\sum p_i X_i,& R&=E\sum p_i\|x_i\|^2,& B&=E\|u\|^2,\\
 A&=E\sum p_i q_i,& T&=E\sum_{ij}p_i p_j\operatorname{tr}(P_iP_j),&
 L&=E(1-\sum p_i^2).
\end{aligned}
$$
Thus $R=A-M$, $0\le B\le R$, $A\le Q$ and $DL\le 2(A-T)$ by averaging the separation bound. Differentiation under expectation is justified by the integrable envelope $\sum_i(|X_i|+\sqrt D|z_i|)$. Gaussian integration by parts in $z_i$ yields
$$
 F'=-\sin\theta\,M+\cos\theta\,\beta\sin\theta\,D L .
$$
For $G$, use $E\langle G,h(G)\rangle=E\,\mathrm{div}\,h(G)$. All vector fields below and their first derivatives have at most polynomial growth because the weights lie in $[0,1]$ and $\nabla p_i=-2t p_i(x_i-u)$. Applying this identity to $h=u$ gives $M=2t(R-B)$. In particular $0\le M\le2tQ$ and $R\le Q$.

The second application controls the error without a maximum over pairs. Use $h=\sum_{ij}p_i p_j P_iP_j G$. The left side is $B$, so
$$
 B=T-2t E\sum_{ij}p_i p_j
   \langle x_i+x_j-2u,P_i x_j\rangle \le T+8tR .
$$
Indeed, the negative inner product is at most
$\|x_i\|^2/2+\|u\|^2+5\|x_j\|^2/2$
by contraction and Young's inequality. Its weighted average is bounded by $4\sum p_i\|x_i\|^2$. Consequently
$$
 M\ge tDL-2tM-16t^2R\ge tDL-20t^2Q .
$$
Substitution cancels the terms involving $DL$ and gives $F'\le20\beta^2Q$. The mean value theorem and $\pi/2\le2$ give the claim using the smooth maximum error $\log n/\beta$ at zero.

## Regular counts and verification

On a common grid of $m$ atoms, $P_i$ averages within the $q_i$ consecutive groups of width $w_i=m/q_i$. Its energy is the sum of squared group sums divided by $w_i$. The trace of a pair is the sum over pairs of groups of their squared intersection sizes divided by $w_iw_j$, unchanged by further refinement. For counts $a<b$, the exact overlap formula gives
$$
 \|P_a-P_b\|_{\rm HS}^2-\frac{2a}3-\frac{b-a}3
 =\frac{2((b-a)^2-\gcd(a,b)^2)}{3b}\ge0.
$$
Take $n=\lfloor H^{3/4}\rfloor$ consecutive counts starting at $\lceil vH\rceil$, $Q=\lceil vH\rceil+n$ and $m=Q!$. The factorial only witnesses existence. Now $D=2vH/3$ works. The independent lower bound $(1-o(1))\sqrt{(3/2)\log H}$ gives the required leading saving $\sqrt{vH\log H}$. Both the comparison loss and the deterministic count penalty are $O(\sqrt H)$.

[NormalMenu](../lean/PseudoRegular/NormalMenu.lean) proves the independent lower bound. [MenuComparison](../lean/PseudoRegular/MenuComparison.lean) proves the finite separation inequality for the overlap sum, constructs the grid and proves the reduction. [MenuError](../lean/PseudoRegular/MenuError.lean) checks the weighted inner product estimate and the argument from the scalar identities and endpoint bounds to the finite inequality. [MenuJoint](../lean/PseudoRegular/MenuJoint.lean) constructs the expected smooth maximum, checks both endpoints, differentiates under the expectation and applies weighted separation.
[MenuCoordinate](../lean/PseudoRegular/MenuCoordinate.lean) lifts the scalar Gaussian identity to individual coordinates. [MenuNormals](../lean/PseudoRegular/MenuNormals.lean) handles the independent term. For the shared term, [MenuProjection](../lean/PseudoRegular/MenuProjection.lean) identifies each grid matrix and [MenuPair](../lean/PseudoRegular/MenuPair.lean) computes its pair traces. The same [weighted integration by parts](../lean/PseudoRegular/MenuDivergence.lean) applies to one weight in [MenuFirst](../lean/PseudoRegular/MenuFirst.lean) and to products of two weights in [MenuSecond](../lean/PseudoRegular/MenuSecond.lean).

[MenuMaximum](../lean/PseudoRegular/MenuMaximum.lean) closes both identities. Its theorem `menu_max_bound` specializes the finite comparison to any strictly increasing list of positive counts $q_i\le Q$ realized on one common grid. With $X_i$ as above and $q_0$ the smallest count, it proves
$$
 E\max_i X_i\ge \sqrt{2q_0/3}\ E\max_i z_i-44\sqrt Q .
$$
The Lean proof covers these histogram projections. The argument for arbitrary orthogonal projections is given on paper above. The theorem `price_saving_lower` gives the lower side of the large-price asymptotic without any moving-window hypothesis.

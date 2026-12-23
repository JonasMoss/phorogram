# Sharper control of the phase approximation

This paper argument strengthens the [finite block coupling](greedy-entrance-audit.md). It uses its notation, especially Sections 1–4 and (C). All estimates are uniform over variance rates $v$ in a fixed compact subinterval of $(0,\infty)$. For every $\epsilon>0$ we get
$$
\boxed{
\sup_{m\ge0}|C_v(2^mR)-C_v(R)|=O_\epsilon(R^{-1/2+\epsilon}),\qquad
P\in C^{0,\alpha}\quad(0<\alpha<1/4).
} \tag{1}
$$
Here $m$ is integral. The constants are not explicit. This controls the Brownian limit, with **no** such rate claimed for a sample histogram. The three changes are a sharper probability of a jump of the Brownian minimizer, a local comparison at small Haar coefficients, and counting only surviving errors.

## 1. Jumps of a Brownian minimum with moving quadratic drift

Let $X(s)$ minimize $Y_s(t)=W(t)+(t-s)^2$ on the line. For every $0<p<1$,
$$
\Pr(X(0)\ne X(h))\le C_p h^p,\qquad h>0.
$$
To see this take $0<h<1/4$, $A=2+|\log h|$ and use the cubic tail in the coupling note to restrict both points to $[-A,A]$ with superpolynomially small error. Suppose they differ by a distance in $[b,2b]$ for dyadic $b\le 2A$. Take a pair of cells of width $b/8$ containing the respective points, at most $O(A/b)$ choices. By monotonicity the old point is on the left. **The two cell minima of $Y_0$ differ by at most $4hb$**, since $0\le Y_0(X(h))-Y_0(X(0))\le 2h(X(h)-X(0))$. This uses the near-tie of the values, a stronger condition than two cone contacts.

Given increments within the cells the difference of minima contains an independent Gaussian increment across the gap, giving probability at most $C h\sqrt b$. For $b\le1$ also apply the outside survival argument in Section 1 of the coupling note. Both contacts give lower cones of slope $K=10(A+1)$ over distance one. On the outer sides of the two cells require survival for time $1/2$ with slack at most the cell oscillation of $W$ plus $Kb$. These outside increments are independent of the two cells and gap. Conditioning on the cell increments and multiplying the three estimates gives after averaging a bound
$$
C h\sqrt b (1+K)^2(\sqrt b+Kb)^2\le C h(1+A)^4 b^{3/2}.
$$
For $b>1$ just use the gap estimate. Summing pairs and scales costs at most $C h(1+A)^5$, which proves the assertion. By rescaling and translation, for the map $F$ of Section 1 of the coupling note, conditionally on $g=|G|>0$,
$$
\Pr(F(x+s)\ne F(x)\mid g)\le C_p(sg^{-2/3})^p. \tag{2}
$$
This holds uniformly for deterministic $x,s$ with $s>0$, also given the sign of $G$.

## 2. Keeping the natural displacement scale

Use the same block with base length $L$, $2^r\asymp L$, and now $M=L^\gamma$ for any sufficiently small fixed $\gamma>0$, say below $1/100$. At level $j$ abbreviate $g=|G_j^*|$. Use the event in Section 2 of the coupling note with $M^6/L\le g\le M$ in place of the old bounds. The total exception probability is $O(rM^6/L)$, by the bounded Gaussian density and the same Gaussian tail estimates. Add the conditions that on $[-2M,2M]$,
$$
|V_j(z)-V_j(y)|\le C M\sqrt{|z-y|}\quad\text{if }|z-y|\ge L^{-1}.
$$
The additional failure is smaller than any power of $L^{-1}$. Cover dyadic distance ranges $[b,2b]$ from $1/L$ to $4M$ by $O(1+M/b)$ intervals of length $4b$ per range and use reflection.

For the actual optimum $q$ and incoming scaled midpoint $d$ in Section 3 of the coupling note compare $q$ to $d$ using (C), integrating the partials on the straight segment in $(z,w)$. For $a=|q-d|\ge L^{-1}$ this gives
$$
a^2/4\le C M^2 a/L+CgM\sqrt a
$$
since $g\ge M^6/L$. Hence $a\le C M g^{2/3}$, also if $a<L^{-1}$.

Use random tilts
$$
\delta_j=M^4 L^{-1}(1+g^{-1/3})
$$
(with arbitrary value at $g=0$), and define $Q_j^\pm=F_j(d_j^\pm\pm\delta_j)$ by the same bracket recursion. On the good event $\delta_j=o(1)$ uniformly. With additional failure smaller than any power, both bracket innovations $Q_j^\pm-(d_j^\pm\pm\delta_j)$ at every step are bounded in absolute value by **both** $M/2$ and $M g^{2/3}$. This uses the conditional scaling law in Section 1 of the coupling note given the higher triples and $G_j^*$, and the unconditional moment bound for the first threshold. As before the brackets stay within the admissible windows.

Suppose $d_j^-\le d\le d_j^+$ but $z=Q_j^->q$. Then $z-d\le M g^{2/3}$ by the innovation bound, and $z-d\ge -C M g^{2/3}$ by the actual displacement bound. Thus along the segment joining the two competitors, $|\partial_z (z-d)^2/4|\le C M g^{2/3}$. As in Section 3 of the coupling note divide by the average $w$ derivative relative to $8G_j^*$, now $1+O(M^2/(Lg))>0$. With $J_d$ as there this gives
$$
J_d(z)-J_d(q)\ge
-C\left(\frac{M^2}{L}+\frac{M^3}{L g^{1/3}}\right)|z-q|.
$$
The tilt to $d_j^--\delta_j$ adds at least $\delta_j(z-q)/2$ to the difference, strictly dominating the error for sufficiently large $L$. This contradicts the definition of $Q_j^-$. Reflection gives the upper bracket. This local comparison avoids dividing a fixed global radius by a small Gaussian coefficient.

## 3. Count only cuts that survive

Apply the unconditional recursion (E), using $E\delta_j=O(M^4/L)$ and conditional unbiasedness given $G_j^*$. It yields
$$
E W_j\le 4M2^{-(r-j)}+C M^4/L.
$$
By (2) applied conditionally on higher triples and $G_j^*$,
$$
\Pr(Q_j^+\ne Q_j^-)\le C_p[(M2^{j-r})^p+(M^4/L)^p].
$$
Indeed $W_j$ is independent of $g$ and the worst negative moment needed for the random tilt is $E g^{-p}<\infty$.

At level zero every unequal endpoint must descend either from an initial endpoint or from an unequal cut at some level $j$. An initial endpoint survives with probability $2^{-r}$. The event of unequal bracket cuts at $j$ does not depend on the current or lower bits. To keep that cut, all $j-1$ subsequent bits must retain its side, of probability $2^{-(j-1)}$. This argument is for the unrestricted bracket chains, before excluding the bad events. Thus the probability of a surviving difference is at most
$$
2^{1-r}+\sum_{j=1}^r 2^{1-j}\Pr(Q_j^+\ne Q_j^-)
\le C_p\left[2^{-r}+(M2^{-r})^p+(M^4/L)^p\right].
$$
Add the exceptional probability $O(r M^6/L)$ and the probabilities of missing the scaled-error envelope of the actual branches. The latter are $O(L^{-3/2})+O_q(r M^{-q})$ for arbitrary fixed $q$ as in Section 5 of the coupling note. Take $p$ near one, $\gamma$ small and $q$ large. Disagreement thus costs $O_\epsilon(L^{-1+\epsilon})$ for every $\epsilon>0$.

With $L\asymp\sqrt R$ this gives (1) by Hölder because the marked outputs have all fixed moments uniformly, either by the draft's high-moment argument or the majorant in [Section 2 of the certificate](greedy-certificate.md). The argument for adjacent roots of lengths $R,(1+\eta)R$ with $\eta R^2\le1$ is identical, adding the bounded initial error and the omitted strip as in Section 6 of the coupling note. Taking $R\asymp\eta^{-1/2}$ as there proves the asserted Hölder result.

Consequently the octave transform in Section 6 of the coupling note is holomorphic on $-1/2<\Re z<2$, and the coefficient for $f=1/2+x$ is $C^{1,\alpha}$ for all $\alpha<1/4$. These are upper bounds on the possible irregularity of the leading term. They do not establish a nonzero Fourier amplitude.

# Cross-validation for linear densities on grids

**Update.** [The middle grid argument](grid-middle.md) extends the order result for both fits down to $n^{3/4}$.

**Corollary, conditional on the cited paper estimates.** For
$f(x)=1+s(x-1/2)$, $0<s<2$, take the Gaussian pilot with even periodic
reflection and least-squares cross-validation on dyadic bandwidths
in $[1/n,1]$ as in [one rule](one-rule.md). Grids are deterministic.
We count the least number of occupied bins.

For $k>0$ the orthonormal cosine coefficients vanish for even indices
and equal $-2\sqrt2 s/(\pi k)^2$ for odd indices. The squared bias is
$$
B_b^2=\frac{8s^2}{\pi^4}\sum_{k\ {\rm odd},\ k>0}
 \frac{(1-\exp(-\pi^2 k^2b^2/2))^2}{k^4}\asymp_s b^3,\quad 0<b\le1.
$$
Sum $C\min(b^4,k^{-4})$ and keep odd indices between $1/b$ and $2/b$
for the lower bound at small $b$. Otherwise use continuity and positivity.

For $M_b=B_b^2+1/(nb)$ the proof of Proposition 5(b) of [one rule](one-rule.md)
gives $M_{\hat b}\le C_f\min_bM_b+n^{-3/4}$ except with probability
$O_D(n^{-D})$ for every fixed $D$. Compare with a dyadic value near
$n^{-1/4}$ and bound each term at $\hat b$ separately to get
$$
c_f n^{-1/4}\le\hat b\le C_f n^{-1/4}
$$
on the same event. Truncation to this interval changes expected counts
by less than any fixed inverse power since each count is at most $n$.

## Consequences for counts

For any measurable choice in $[c n^{-1/4},C n^{-1/5}]$, the proof of
[grid pilots](grid-pilots.md), Corollary 3, bounds the expected integrated
squared cell suprema of centered slope noise by $O(1/(n b_1^3))=O(n^{-1/4})$
with $b_1=c n^{-1/4}$. Away from end strips of width $n^{-1/5}\log n$
the slope bias is smaller than any inverse power by the Gaussian tail.
It is bounded on the strips. This gives $\mathbb E D_n=o(1)$ in
[pilot at the second transition](pilot-second.md). For the stronger
cutoff $\eta=n^{-52/500}$ in §5, enlarging bad interior cells to groups
of $a=\lceil\log n\rceil$ costs $O_P(a n^{104/500-1/4})=o_P(1)$ in
length. Enlarging the strips adds $O(a/n^{1/3})$. This substitutes
for the bandwidth estimate in §5 without changing its subsequent errors,
as checked in the [pilot review](../reviews/pilot-intermediate.md).

Thus [one-cell moves](pilot-intermediate.md) and §5 together give
$$
\Pr(m_g^-\ge c_f J)\to1,\qquad
J=n^{4/15}G^{1/5},\quad n^{3/2}(\log n)^{18}\le G=o(n^2).
$$
For the mean upper bound apply [normal grid count](normal-grid-count.md),
Theorem 1, as in the [second transition review](../reviews/pilot-second.md).
Partition into finitely many fixed shells of probability at most $1/2$
and density ratio at most two. Take dyadic $p_U\asymp T=n^{1/3}$, so
$s_U\asymp_f1$. Shell blocks and slope cells meet boundedly many of each
other, so $\mathbb E D_n=o(1)$ bounds the average expected squared
derivative supremum on each shell. Summing the reflected Gaussian
derivative tails gives $|g'|\le C b^{-2}=O(n^{1/2})$ deterministically.
This verifies (B) even for a selected bandwidth, giving
$\mathbb E m_g^-=O_f(T^{4/5}G^{1/5}+T\log n)=O_f(J)$ in this range.

For $G/n^2\to d\ge (1+s/2)^3/(3s)$, including infinity, Theorem 1
of [pilot at the second transition](pilot-second.md) instead gives
$m_g^-/m_f^-\to_P1$. All these conclusions apply to the original
cross-validated pilot by the truncation argument above. Equality of
leading counts in the shrinking regime remains open.

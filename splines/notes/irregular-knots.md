# Irregular knots and mean integrated squared error

**Lean status.** [Irregular.lean](../lean/Irregular.lean) proves the exact MISE
identity for integrable $f,f^2$ under the interval sampling law. It proves
sufficiency for $H^1$ densities in integral form and necessity from
consistency at the uniform and linear test densities. The extension to
all bounded densities and the reciprocal-width criterion below are
mathematical proofs outside Lean.

## Fixed designs

At sample size $n$ let a deterministic partition of $[0,1]$ have $m_n$
positive widths $w_{nj}$ and maximum width $h_n$. The ordinary bin-count
histogram is MISE consistent at every bounded density if and only if
$$
h_n\to0,\qquad m_n/n\to0.
$$
It is MISE consistent at every square-integrable density if and only if,
in addition,
$$
\sup_n n^{-2}\sum_j w_{nj}^{-1}<\infty.
$$
Both statements concern each fixed density, not uniform convergence over
the whole class.

### Proof

Let $P_n$ denote cell averaging, and put $L_n(x)=1/w_{nj}$ on cell $j$.
The binomial variance formula and orthogonality give exactly
$$
\mathbb E_f\|\widehat f_n-f\|_2^2
=\|f-P_nf\|_2^2+\frac{\langle f,L_n\rangle-\|P_nf\|_2^2}{n}.
$$
The uniform density has risk $(m_n-1)/n$. The density $2x$ has squared
bias $\sum_j w_{nj}^3/3\ge h_n^3/3$. This proves the first two necessary
conditions. Shrinking mesh guarantees convergence of cell averages in
$L^2$ by continuous approximation and contractivity. Bounded densities
have variance at most $\|f\|_\infty m_n/n$.

For all $L^2$ densities the remaining question is whether
$\langle f,L_n/n\rangle\to0$, since $\|P_nf\|_2^2/n\to0$.
Convergence already holds for bounded functions by $m_n/n\to0$.
It extends by density if $\|L_n/n\|_2$ is bounded. Conversely convergence
at every density implies convergence at every real $L^2$ function by
normalizing its nonzero positive and negative parts separately. Uniform
boundedness now forces $\sup_n\|L_n/n\|_2<\infty$. Squaring gives precisely
the reciprocal-width condition. $\square$

For example, take a first bin of width $n^{-3}$ and divide the rest into
$\lceil n^{1/3}\rceil$ equal bins ($n\ge2$). For $f(x)=(3/5)x^{-2/5}$
on $(0,1]$, the first bin alone contributes $n^{1/5}(1-n^{-9/5})$
to the variance. For bounded densities that same tiny bin contributes
at most $\|f\|_\infty/n$.

## Rates and phorograms

For $H^1$ densities the cellwise argument in Histogram.lean gives
$\sum_j w_{nj}^2\int_{I_{nj}}|f'|^2$ as a squared-bias bound. For smooth
phorograms the written approximation result gives squared bias
$O(h_n^{2\min(s,k+1)})$. For bounded targets the linear or constrained
oracle variance term is at most $(\dim V_n-1)\|f\|_\infty/n$ when
constants belong to the space. Thus $h_n=O(1/m_n)$ suffices for the
usual upper rates on bounded Sobolev balls, including $s>1/2$ by embedding.

For a deterministic linear projection fit with bounded basis functions,
replace $L_n$ by $\sum_\ell e_{n\ell}^2$ for an orthonormal basis.
The same exact risk formula applies with $P_n$ the orthogonal projection.
Assuming strong convergence $P_n\to I$ and $\dim V_n=o(n)$, boundedness
of $\|L_n/n\|_2$ is necessary and sufficient for MISE consistency at
every $L^2$ density. Sufficiency passes to projection onto all densities.
Necessity for nonlinear corrections does not follow from this argument.

## Same-sample selection

Start from a regular grid of $\lceil n^{1/3}\rceil$ bins and insert the
two boundaries of a length $n^{-3}$ interval containing $X_1$, shifting
it inside $[0,1]$ near the endpoints. Under the uniform density, almost
surely the resulting cell containing $X_1$ has width at most $n^{-3}$.
It contributes at least $n$ to $\int\widehat f_n^2$, so squared error is
at least $n-1$. Independent pilot selection permits conditioning on the
grid, with the risk bounds then averaged over the pilot.

## Explicit irregular-grid rate

For $m=\lceil n^{1/3}\rceil$, $h\le C/m$ and $f\le M$, the formalized
bound is $(C^2\|f'\|_2^2+2M)n^{-2/3}$. For example, split one cell of
the uniform $(m-1)$-cell grid into two positive pieces of any lengths.
For $m\ge2$ this satisfies $h\le2/m$ irrespective of the split.

Related work: [Lugosi and Nobel (1996)](https://nobel.web.unc.edu/wp-content/uploads/sites/13591/2017/01/histdens.pdf)
concerns almost-sure $L^1$ density consistency for data-dependent partitions.
The MISE derivations here use deterministic grids except in the selection example.

# Phorograms on Sobolev balls of arbitrary smoothness

This extends the [integer endpoint proof](phorogram-theorem.md).
Here $s$ always denotes target smoothness, $k$ the order of vanishing,
$r=k+1$ the approximation order, and $m$ the number of cells.
Use the ordinary nonperiodic restriction spaces $H^s(0,1)$, with equivalent
weak-derivative norms at integer orders. No endpoint conditions are imposed.

## Theorem

Use the one-sided generator, initial space and partition of the endpoint
theorem with its smoothness index replaced by $r$. Thus $k\ge1$,
$G\in C^{k+1}[0,1]$ on its right branch, $G^{(j)}(0)=0$ for $j<k$,
$c=G^{(k)}(0)\ne0$, and $\mathcal A\subset H^{k+1}$ contains constants
and maps isomorphically to $\mathbb R^k$ by its first $k$ traces.
Write $V$ for the phorogram space with the $m$ left endpoints as knots,
$h$ for maximum cell length and $\mathcal D$ for the square-integrable
densities. The ordinary histogram with $k=0$ is included separately.

For every real $s>0$, put $\beta=\min(s,r)$. Then
$$
\operatorname{dist}_2(f,V)\le C h^\beta\|f\|_{H^s},
\qquad
\sup_{f\in\mathcal D,\ \|f\|_{H^s}\le R}
\operatorname{dist}_2(f,V\cap\mathcal D)\le C_R h^\beta.
$$
These approximation bounds hold for arbitrary partitions. On deterministic
quasi-uniform grids (each cell length at least $\eta h$ for fixed $\eta>0$),
each of the three estimates from the endpoint theorem satisfies
$$
\sup_{f\in\mathcal D,\ \|f\|_{H^s}\le R}
\mathbb E_f\|\widehat f-f\|_2^2
\le C_{R,\eta}\left(m^{-2\beta}+m/n\right).
$$
These are constrained empirical least squares, projection of the linear
fit onto all densities, and normalization of its positive part.
Taking $m\asymp n^{1/(2\beta+1)}$ gives $O(n^{-2\beta/(2\beta+1)})$.
The constants may depend on the fixed spaces, generator and smoothness.
This is an upper bound, with no claim of saturation for smoother targets.

## Proof

### Approximation

For ordinary histograms use the cell-average projection. It preserves
densities, is contractive on $L^2$, and has error at most $h\|f'\|_2$
on $H^1$. Interpolation of the error operator yields the result for
$0<s<1$. For $k\ge1$ the same interpolation argument between $L^2$
and $H^r$ for $I-\Pi_V$ gives the linear approximation bound. For
$s\ge r$ both conclusions follow directly by embedding and the endpoint
theorem. It remains to preserve positivity for $0<s<r$.

We use two consequences of the endpoint proof, before normalization.
For $w\in H^r$ there is $v\in V$ with
$$
v\ge w,\qquad \|v-w\|_2\le C h^r\|w\|_{H^r}.
$$
This construction never uses the sign of $w$. Also, on the auxiliary
equal blocks $B_i$ of length $H\asymp h$ used there, every continuous
$e$ has a smooth majorant $M(e)\ge |e|$ with
$$
\|M(e)\|_2+h^r\|M(e)\|_{H^r}\le C\|e\|_B,\qquad
\|e\|_B^2=H\sum_i\sup_{B_i}|e|^2.
$$
We take $h$ small. For coarse meshes the constant density suffices.

**Case $0<s\le1$.** Extend $f$ by reflection across both endpoints
on $(-1,2)$ and multiply by a nonnegative smooth cutoff supported there
and equal to one on $[0,1]$. This linear extension is bounded at $L^2$
and $H^1$, hence at $H^s$ by interpolation. It preserves nonnegativity.
Convolve with a smooth compactly supported probability kernel at scale
$h$ and restrict to get $w\ge0$. Then
$$
\|w-f\|_2+h^r\|w\|_{H^r}\le C h^s\|f\|_{H^s}.
$$
Indeed $|1-\widehat\rho(h\xi)|\le C\min(1,h|\xi|)$ controls the error,
and rapid decay of $\widehat\rho$ controls the smoothing term.

**Case $1<s<r$.** Take an extension $F\in H^s(\mathbb R)$ with norm
at most twice the restriction norm, and restrict its Fourier truncation
to $|\xi|\le h^{-1}$ back to the interval, obtaining $u$. By Plancherel,
$$
\|f-u\|_2+h\|(f-u)'\|_2+h^r\|u\|_{H^r}\le C h^s\|f\|_{H^s}.
$$
On each block the elementary scaled $H^1$ inequality gives
$H\sup_{B_i}|e|^2\le C(\|e\|_{2,B_i}^2+H^2\|e'\|_{2,B_i}^2)$.
Thus $\|f-u\|_B\le C h^s\|f\|_{H^s}$. Set $w=u+M(f-u)$.
Then $w\ge f\ge0$ and the same two-term smoothing estimate as in the
first case holds for $w$.

In both cases the endpoint majorant gives $v\in V$ with $v\ge w\ge0$
and $\|v-f\|_2\le C_R h^s$. For small enough $h$, $Z=\int v\ge1/2$
and $|Z-1|\le\|v-f\|_2$. Hence $v/Z\in V\cap\mathcal D$ has error at
most $2(1+R)\|v-f\|_2$. In the low-smoothness case we do not assert
that a bounded phorogram dominates the original density.

### Variance without a bounded density assumption

We prove the inverse inequality
$$
\|v\|_\infty\le C_\eta h^{-1/2}\|v\|_2,\qquad v\in V. \tag{1}
$$
For histograms this follows cell by cell. Otherwise write $v=a+\sum b_i
G(\cdot-t_i)$ and choose the trace basis $a_j\in\mathcal A$ with
$a_j^{(\ell)}(0)=\delta_{j\ell}$ for $0\le j,\ell<k$. Write
$a=\sum\alpha_j a_j$. On the first cell of length $d$, the rescaled
functions $d^{-j}a_j(dy)$ and $d^{-k}G(dy)$ converge uniformly on
$[0,1]$ to $y^j/j!$ and $cy^k/k!$ as $d\downarrow0$. Their Gram matrix
is uniformly positive definite by independence of the limits, and for
larger $d$ by continuity and the traces at zero. Consequently
$$
|\alpha_j|\le C_\eta h^{-j-1/2}\|v\|_2. \tag{2}
$$

Define $T=cI+G^{(k+1)}*$ using causal convolution. As in the endpoint
proof $T^{-1}=c^{-1}I+K*$ with bounded kernel $K$. Indeed the convolution
powers of a kernel bounded by $M$ are bounded for power $p\ge1$ by
$M^p/(p-1)!$ on this interval. Taylor's formula gives
$T[(x-t)_+^k/k!]=G(x-t)$. Thus $z=T^{-1}v$ is a piecewise polynomial
of degree at most $k$ plus $\sum_j\alpha_j u_j$, where $u_j=T^{-1}a_j$,
and $\|z\|_2\le C\|v\|_2$.

Each $u_j$ belongs to $W^{j,\infty}$ with a fixed norm bound. Indeed
$a_j\in H^{k+1}$ and its traces below order $j$ vanish, so taking up to
$j$ weak derivatives of $K*a_j$ places those derivatives on $a_j$
without boundary terms. On a cell $I$ approximate $u_j$ by its Taylor
polynomial of degree $j-1$ at the left endpoint for $j\ge1$, and by zero
for $j=0$. The uniform error is at most $C h^j$. By (2) there is therefore
a polynomial $p_I$ of degree at most $k$ with
$$
\|z-p_I\|_{\infty,I}\le C_\eta h^{-1/2}\|v\|_2,\qquad
\|p_I\|_{2,I}\le C_\eta\|v\|_2.
$$
The fixed-degree polynomial inverse inequality on $I$ bounds
$\|p_I\|_{\infty,I}$ by $C|I|^{-1/2}\|p_I\|_{2,I}$ by scaling.
Taking the maximum over cells and using boundedness of $T$ on $L^\infty$
proves (1).

For any orthonormal basis $(e_j)$ of $V$, (1) gives a.e.
$$
\sum_j e_j(x)^2=\sup_{\|v\|_2=1,\ v\in V}|v(x)|^2\le C_\eta/h.
$$
Integrating against any density shows that the total coefficient variance
is at most $C_\eta/(nh)\le C_\eta m/n$. Substituting into the three risk
inequalities of the endpoint theorem proves the claim. $\square$

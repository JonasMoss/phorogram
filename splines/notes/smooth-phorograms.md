# Smooth one-sided generators and initial spaces

The [density estimation theorem](phorogram-theorem.md) proves the same
order with positivity and unit mass imposed inside the space, and gives
risk bounds for all three estimators.

Use the definitions in [Phorograms](phorograms.md). Set each generator to
zero for negative arguments. Use the left endpoints of a partition
$0=t_0<\cdots<t_m=1$ of mesh $h$. The zero knot matters throughout.
All derivatives at zero are from the right.

## An exponential example

For $G(x)=1-e^{-x}$ on $x\ge0$, take $\mathcal A=\operatorname{span}\{1\}$.
Writing $u(x)=1-e^{-x}$ gives the exact identity
$$
G(x-t)=e^t(u(x)-u(t))_+.
$$
Thus the space consists of continuous linear splines in $u$ with knots
$u(t_j)$. Equivalently the pieces in $x$ are $a_j+b_j e^{-x}$ and meet
continuously. The zero knot already supplies the second initial function.
The interpolation weights in a cell are $1-w,w$ with
$w=(u(x)-u(t_j))/(u(t_{j+1})-u(t_j))$. They preserve nonnegativity.
The least-squares criterion still integrates against $dx$.

## A sufficient choice of initial space

Suppose $k\ge1$, $G\in C^{2k}[0,1]$ on the right branch, and
$$
G(0)=\cdots=G^{(k-1)}(0)=0,\qquad c=G^{(k)}(0)\ne0.
$$
Take $\mathcal A=\operatorname{span}\{1,G',\ldots,G^{(k-1)}\}$.
More generally, any $k$-dimensional initial space in $H^{k+1}$ containing
constants works if the map $a\mapsto(a(0),\ldots,a^{(k-1)}(0))$ is
invertible. For this general version only $G\in C^{k+1}[0,1]$ is needed.
The derivative choice works by triangularity in reverse derivative order.
The polynomial choice $\mathbb P_{k-1}$ always works.

**Proposition.** For every $f\in H^{k+1}[0,1]$,
$$
\inf_{v\in V}\|f-v\|_2\le C_{G,\mathcal A,k}h^{k+1}\|f\|_{H^{k+1}}.
$$
There is no lower bound on the spacing of adjacent knots.

### Proof

Choose $a\in\mathcal A$ matching the derivatives of $f$ through order
$k-1$ at zero. Choose $b$ so $r=f-a-bG$ also has zero $k$th derivative
there. Boundedness of the Sobolev traces and finite dimensionality give
$\|r\|_{H^{k+1}}\le C\|f\|_{H^{k+1}}$.

Write $*$ for causal convolution. Solve
$$
cq+G^{(k+1)}*q=r^{(k+1)}.
$$
The inverse is bounded on $L^2$. Indeed the $j$th power of convolution
by $G^{(k+1)}/c$ has operator norm at most
$\|G^{(k+1)}/c\|_\infty^j/j!$ by integration over the ordered simplex
and Young's inequality. The Neumann series converges. Differentiating
$G*q$ weakly $k+1$ times gives the left side, and its initial derivatives
through order $k$ vanish. Hence
$$
f=a+bG+G*q,\qquad \|q\|_2\le C\|f\|_{H^{k+1}}.
$$

For any $z\perp V$ define $F(t)=\int_t^1G(x-t)z(x)\,dx$.
It vanishes at every knot and at 1. By reflection the same differentiation
formula gives $\|F^{(k+1)}\|_2\le C\|z\|_2$ and $F\in H^{k+1}$.
On a block of $k+1$ adjacent cells, repeated Rolle gives at least one
zero of each derivative through order $k$. For a function with a zero
on an interval $I$, $\|w\|_{2,I}\le |I|\|w'\|_{2,I}$ by integration.
Iterating gives $\|F\|_{2,I}\le((k+1)h)^{k+1}\|F^{(k+1)}\|_{2,I}$.
Sum squares over all such blocks, with overlap at most $k+1$.
If $m<k+1$, use the trivial approximation by zero and $h\ge1/k$.
Otherwise Fubini gives
$$
|\langle f,z\rangle|=|\langle q,F\rangle|
\le C h^{k+1}\|f\|_{H^{k+1}}\|z\|_2.
$$
Taking the supremum over unit vectors orthogonal to $V$ proves the result.

## Examples

| Right branch | $k$ | Initial basis | Pieces on each cell |
|---|---|---|---|
| $x^k$ | $k\ge1$ | $1,x,\ldots,x^{k-1}$ | Polynomials of degree at most $k$ |
| $1-e^{-x}$ | 1 | $1$ | $1,e^{-x}$ |
| $1-\cos x$ | 2 | $1,\sin x$ | $1,\sin x,\cos x$ |
| $1-(1+x)e^{-x}$ | 2 | $1,xe^{-x}$ | $1,e^{-x},xe^{-x}$ |
| $(1-e^{-x})^k$ | $k\ge1$ | $1,u,\ldots,u^{k-1}$ | Polynomials in $u=1-e^{-x}$ of degree at most $k$ |

The last row follows by raising the exponential identity to the $k$th
power. In each row the pieces join with $k-1$ continuous derivatives.
These exact local descriptions use special translation identities.
The approximation bound itself needs no such identities.

On uniform partitions $D\le m+k$. Projection after least squares therefore
gives MISE $O(m^{-2(k+1)}+m/n)$ on a fixed $H^{k+1}$ ball of densities
by the risk bound and one-dimensional Sobolev embedding. Taking
$m\asymp n^{1/(2k+3)}$ gives $O(n^{-2(k+1)/(2k+3)})$.

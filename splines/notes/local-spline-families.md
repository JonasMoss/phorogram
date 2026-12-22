# Local spline families at every order

[Order and initial space](recognizing-phorograms.md) · [Ordinary theory](ordinary-sobolev.md) ·
[Plug-in theorem](phorogram-plugin.md)

Work over the reals on $[0,1]$. At order $s\ge2$ require a common
$s$-dimensional space of pieces containing constants, simple knots,
matching derivatives through order $s-2$, and one translated generator
as in the [local test](recognizing-phorograms.md). Write $D=d/dx$.
Normalize the right branch by $g^{(s-1)}(0)=1$. Changing this nonzero
scale changes no fitted space.

## 1. Classification

**Theorem.** The local families at order $s$ are in one-to-one
correspondence with the real monic polynomials
$$
 P(z)=z^s+a_{s-1}z^{s-1}+\cdots+a_1z .
$$
There are $s-1$ free real coefficients. Equivalent choices of basis or
initial complement describe the same family. The histogram starts the
list at $s=1$ with $P(z)=z$.

For each $P$ the full prescription is
$$
 \mathcal N=\ker P(D),\qquad
 P(D)g=0,\quad (g(0),\ldots,g^{(s-1)}(0))=(0,\ldots,0,1),
 \qquad \mathcal L f=P(D)f .
$$
Use the causal extension of $g$ at each knot including zero. One
initial space is $\operatorname{span}\{1,g',\ldots,g^{(s-2)}\}$,
with just the constant at order two. Equivalently use all of
$\mathcal N$ and only the interior knots.

**Proof.** By the local test, $g^{(s-1)}$ is a constant linear
combination of $1,g,\ldots,g^{(s-2)}$. Differentiating produces the
displayed operator. Conversely the normalized initial-value problem
has a unique solution. Since $P(0)=0$, constants are in its kernel.
The [matching-piece argument](phorogram-null-spaces.md) identifies the
whole spline space and the residual. If two monic polynomials give
the same piece space, their difference annihilates all its members.
The initial derivatives through order $s-1$ can be prescribed
arbitrarily there, so every coefficient of the difference is zero.
This also shows that the only freedom lost by normalization of the
generator is a scalar. $\square$

### Reading and constructing the pieces

Take the roots of $P$ with multiplicities. One root is always zero.
The other $s-1$ roots may be real or occur in conjugate pairs.

| Root of multiplicity $m$ | Functions in a real basis, $0\le j<m$ |
|---|---|
| $0$ | $x^j$ |
| Real $\lambda\ne0$ | $x^j e^{\lambda x}$ |
| Pair $\alpha\pm i\omega$, $\omega>0$, multiplicity $m$ each | $x^je^{\alpha x}\cos(\omega x)$ and $x^je^{\alpha x}\sin(\omega x)$ |

Indeed $(D-\lambda)^m$ kills $e^{\lambda x}$ times a polynomial of
degree below $m$. The kernels of relatively prime factors form a
direct sum by the polynomial Bézout identity. Taking real and
imaginary parts gives $s$ independent real solutions.

There is also a recursion for the normalized right branch. Start with
$g_1=1$ for the mandatory zero root. For each remaining root $\lambda$
replace the current branch by
$$
 g_{j+1}(x)=\int_0^x e^{\lambda(x-t)}g_j(t)\,dt .
$$
Then $(D-\lambda)g_{j+1}=g_j$ and $g_{j+1}(0)=0$. Induction gives the
normalized initial data and the product operator. Uniqueness makes the
final answer real and independent of the ordering of the roots.

### Order three

Write $P(z)=z(z^2+az+b)$. The residual is $f'''+af''+bf'$. The
discriminant $a^2-4b$ separates the entire two-parameter family.

| Remaining roots | Basis of $\mathcal N$ |
|---|---|
| $0,0$ | $1,x,x^2$ |
| $0,\lambda$ with $\lambda\ne0$ | $1,x,e^{\lambda x}$ |
| Distinct nonzero real $\lambda,\mu$ | $1,e^{\lambda x},e^{\mu x}$ |
| Repeated nonzero real $\lambda$ | $1,e^{\lambda x},xe^{\lambda x}$ |
| $\alpha\pm i\omega$, $\omega>0$ | $1,e^{\alpha x}\cos(\omega x),e^{\alpha x}\sin(\omega x)$ |

### Order four

Now $P(z)=z(z^3+az^2+bz+c)$. The three remaining roots are all
real, allowing repetitions, or one is real and two are a conjugate
pair. For instance $P(z)=z^2(z^2+\omega^2)$ has pieces in
$\operatorname{span}\{1,x,\cos(\omega x),\sin(\omega x)\}$, while
$P(z)=z(z+\lambda)^3$ for $\lambda\ne0$ gives
$\operatorname{span}\{1,e^{-\lambda x},xe^{-\lambda x},x^2e^{-\lambda x}\}$.

## 2. An optional restriction from reflection symmetry

Suppose reflecting the data and knots by $x\mapsto1-x$ should leave
the **same fixed family** available. This is a choice about the model,
independent of how coefficients or knots are estimated.

**Proposition.** Reflection preserves the family exactly when
$$
 P(-z)=(-1)^s P(z).
$$
Thus only $\lfloor(s-1)/2\rfloor$ coefficients remain free.

**Proof.** Reflection $R$ satisfies $DR=-RD$. The reflected piece
space is the kernel of the monic polynomial $(-1)^sP(-D)$. The
uniqueness part of the theorem gives necessity already on one cell.
Conversely reflection preserves the derivative matching conditions
and reverses the cells, so equality suffices on every grid. $\square$

| Order | General reflection-invariant operator | Free coefficients |
|---|---|---:|
| 1 | $D$ | 0 |
| 2 | $D^2$ | 0 |
| 3 | $D^3+aD$ | 1 |
| 4 | $D^4+aD^2$ | 1 |
| 5 | $D^5+aD^3+bD$ | 2 |
| 6 | $D^6+aD^4+bD^2$ | 2 |

For $s=3,4$ this leaves three types, with $\omega>0$. The entries
below are normalized right branches.

| Parameter | Order three | Order four |
|---|---|---|
| $a=0$ | $x^2/2$ | $x^3/6$ |
| $a=\omega^2$ | $(1-\cos(\omega x))/\omega^2$ | $(\omega x-\sin(\omega x))/\omega^3$ |
| $a=-\omega^2$ | $(\cosh(\omega x)-1)/\omega^2$ | $(\sinh(\omega x)-\omega x)/\omega^3$ |

The order-four branch is the integral of the corresponding order-three
branch. For these invariant families $|P(D)(Rf)|=R|P(D)f|$, so the
optimal intensity reflects with the density. A fixed nonzero order-two
exponential parameter fails this symmetry. Allowing its sign to change
under reflection preserves the *collection* of exponential models.

### The complete paired classification

**Theorem.** For $m\ge0$, the reflection-invariant families at orders
$2m+1$ and $2m+2$ are each parametrized by an arbitrary real monic
polynomial $Q$ of degree $m$. The corresponding pair is
$$
 P_{2m+1}(D)=D Q(D^2),\qquad
 P_{2m+2}(D)=D^2 Q(D^2).
$$
For the same $Q$, the normalized right branches satisfy
$$
 g_{2m+2}(x)=\int_0^x g_{2m+1}(t)\,dt .
$$

**Proof.** An odd polynomial is $zQ(z^2)$. An even polynomial
vanishing at zero is $z^2Q(z^2)$. Both factorizations are unique,
and each form suffices by the reflection test. The even operator
is the odd one times $D$. Thus the integral solves its homogeneous
equation with exactly the normalized initial derivatives. $\square$

The two piece spaces have the same nonzero characteristic roots.
If zero has multiplicity $k$ in $Q$, their polynomial parts are
$\mathbb P_{2k}$ and $\mathbb P_{2k+1}$, respectively. In particular,
every even-order invariant family contains all affine functions.

Factor $Q$ over the reals. The following table lists the extra modes
from one occurrence of a factor, with $u,\omega>0$.

| Roots of $Q$ | Factor of $P(D)$ | Effect on pieces |
|---|---|---|
| $0$ | $D^2$ | Extend the polynomial part by two degrees |
| $-\omega^2$ | $D^2+\omega^2$ | $\cos(\omega x),\sin(\omega x)$ |
| $u^2$ | $D^2-u^2$ | $\cosh(ux),\sinh(ux)$ |
| $(u\pm i\omega)^2$ | $D^4+2(\omega^2-u^2)D^2+(u^2+\omega^2)^2$ | $e^{\pm ux}\cos(\omega x),e^{\pm ux}\sin(\omega x)$ |

For a nonzero root or conjugate pair repeated $k$ times, multiply
the corresponding modes by $1,x,\ldots,x^{k-1}$. The table is
exhaustive since the characteristic roots above each nonzero root
of $Q$ are its two square roots. The last row is the first possibility
that requires two parameters even for one irreducible real factor.

**Orders five and six.** Here $Q(y)=y^2+ay+b$. If $a^2-4b>0$,
combine the modes of two distinct real roots using their signs.
If $a^2-4b=0$, use the repeated-root rule. If $a^2-4b<0$, the last
row applies. For example, $Q(y)=y^2+4$ has characteristic roots
$\pm1\pm i$ in addition to zero. The order-five piece basis is
$$
 1,\quad e^x\cos x,\quad e^x\sin x,\quad
 e^{-x}\cos x,\quad e^{-x}\sin x .
$$
The order-six basis adds $x$. Reflection exchanges growing and decaying
modes and mixes sine with cosine, preserving their joint span.

## 3. What if the orders should also fit together?

Here nesting refers to **one-interval spaces** $\mathcal N_s$.
Whole spline spaces on a common grid need not be nested across orders,
since the higher order requires more continuity at knots.

**Corollary.** If $\mathcal N_s\subset\mathcal N_{s+1}$ at each step
starting with constants, and every order is reflection invariant,
the only hierarchy is the ordinary polynomial one.

**Proof.** Inclusion is equivalent to $P_s$ dividing $P_{s+1}$.
Divide and observe that the remainder has degree below $s$ and
annihilates every solution of $P_s(D)v=0$, so is zero by arbitrary
initial data. The quotient is monic linear. By the two parity
identities it must be odd and hence equals $z$. Induct from $P_1=z$.
$\square$

**Nesting every second order.** Within either parity, requiring only
$\mathcal N_s\subseteq\mathcal N_{s+2}$ gives precisely
$$
 P_{s+2}(D)=P_s(D)(D^2+\theta_s),\qquad \theta_s\in\mathbb R.
$$
Indeed the quotient is monic quadratic and even, and the converse
follows by divisibility. Starting from order one or two, this produces
exactly the families whose $Q$ has only real roots, since each step
appends one real linear factor to $Q$. Thus the polynomial,
trigonometric and hyperbolic choices suffice at every step of such a
hierarchy. A complex conjugate pair in $Q$ requires adding four orders
at once if reflection and inclusion are both to be preserved.

**A different choice for a directional model.** Suppose every order
uses polynomials of degree below $s$ in one common increasing
coordinate $u(x)$, so $\mathcal N_s=\operatorname{span}\{1,u,\ldots,u^{s-1}\}$.
Normalize $u(0)=0$, $u'(0)=1$. Locality at order two already forces
$$
 u(x)=(e^{\lambda x}-1)/\lambda
$$
with the continuous interpretation $u=x$ at $\lambda=0$. Conversely
at every order these choices give
$$
 P_s(z)=\prod_{j=0}^{s-1}(z-j\lambda),\qquad
 g_s(x)=\frac{u(x)^{s-1}}{(s-1)!}.
$$
For $\lambda\ne0$ the powers of $u$ span the same space as the
exponentials $e^{j\lambda x}$ by the binomial formula. The normalized
branch has the required initial derivatives. Thus a single parameter
works across all orders, including our $\lambda=-1$ example. The
case $\lambda=0$ recovers the polynomial hierarchy.

## 4. Statistical interpretation

For fixed $s$ and fixed $P$ the [oracle and plug-in results](ordinary-sobolev.md)
apply with residual $P(D)f$. On $\{f>0\}$ the optimal intensity is
$$
 a_{f,P}=\left(\frac{2sC_s|P(D)f|^2}{f}\right)^{1/(2s+1)} .
$$
The Sobolev order, Bernoulli constant and power of $n$ stay fixed.
The piece space decides which features cost no interior knots. For
example a density proportional to $2+\cos(\omega x)$ is already a
single piece for $D^3+\omega^2D$ and has zero leading constant there.
The ordinary quadratic family sees a nonzero third derivative.
Estimating operator coefficients from the observations would be a
separate selection problem. No uniformity over varying roots is assumed.

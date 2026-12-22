# How to read the order and choose the initial space

[Ordinary theory](ordinary-sobolev.md) · [Residual operator](phorogram-null-spaces.md) ·
[Count plug-in](phorogram-plugin.md)

Write $g$ for the right branch and $G$ for its extension by zero on
the left. Include the knot at zero. The **initial space** $\mathcal A$
is supplied separately. The **one-interval space**
$\mathcal N=\mathcal A+\operatorname{span}\{g\}$ includes that zero knot.

## 1. What order means

Look for the first nonzero right derivative, counting the value as
derivative zero. In the ordinary smooth one-sided class,
$$
 k=\min\{j:g^{(j)}(0+)\ne0\},\qquad s=k+1.
$$
For $s\ge2$ require $g\in C^s[0,1]$ and a compatible start as below.
Equivalently $g(x)=c x^{s-1}/(s-1)!+O(x^s)$ near zero with $c\ne0$.
The order-one case in our statistical theorems is the ordinary
histogram $g=1$, with $\mathcal A=\mathcal N=\operatorname{span}\{1\}$.
A general branch with a nonzero value at zero needs separate treatment.

**What a knot does.** An interior translate with coefficient $b$
preserves the derivatives through $s-2$ and adds a jump $bc$ in
derivative $s-1$. An active interior knot therefore prevents the fit
from lying in $H^s$. In fact the distributional $s$th derivative
contains the point mass $bc\,\delta_t$ at that knot.

**What the target class means.** For a compatible start,
$$
 H^s(0,1)=\mathcal N\ \oplus\
 \left\{\frac1c G*q:q\in L^2(0,1)\right\},
 \qquad (G*q)(x)=\int_0^x g(x-y)q(y)\,dy.
$$
The two coordinates of a target are its initial data and its
square-integrable residual $q=\mathcal L f$. Indeed the integral term
has all initial traces through $s-1$ zero and its $s$th derivative
after division by $c$ is $(I+(g^{(s)}/c)*)q$. This is boundedly
invertible by the [Volterra argument](phorogram-null-spaces.md).
The other summand sets the traces freely. In particular
$$
 \|f\|_{H^s}\asymp \sum_{j=0}^{s-1}|f^{(j)}(0)|+\|\mathcal Lf\|_2.
$$
This identifies the same Sobolev space for many different residuals.
The histogram version is the fundamental theorem of calculus.

**What the approximation rate means.** The [mesh theorem](phorogram-theorem.md)
gives root $L^2$ error $O(h^s)$ for targets in $H^s$. On equal cells,
the [sharp expansion](ordinary-sobolev.md) gives, for each fixed such target,
$$
 h^{-2s}\operatorname{dist}_2(f,V_h)^2
 \longrightarrow C_s\|\mathcal Lf\|_2^2.
$$
The limit is positive exactly outside $\mathcal N$. Thus the order
also identifies the ordinary regular-grid saturation exponent. This
statement uses the linear approximation space before density projection.

## 2. Which initial functions are needed?

For $s\ge2$ the translates supply no initial derivatives below order
$s-1$. The zero knot supplies derivative $s-1$. Choose $s-1$ functions
in $H^s$, including $1$, able to set the remaining data
$$
 f(0), f'(0),\ldots,f^{(s-2)}(0)
$$
independently. Equivalently the matrix $[a_i^{(j)}(0)]_{0\le j\le s-2,i}$
must be nonsingular. The polynomial choice $\mathcal A=\mathbb P_{s-2}$
always works. A generator-based choice is
$$
 \mathcal A_g=\operatorname{span}\{1,g',\ldots,g^{(s-2)}\},
$$
provided these functions lie in $H^s$. The derivative list is empty
for $s=2$. In reverse derivative order the nonconstant functions have
successive leading powers $x,\ldots,x^{s-2}$, proving the trace test.
Derivatives here are taken on the right branch.

Two choices giving the same $\mathcal N$ give identical fits. Changing
$\mathcal N$ can change the residual and therefore the knot density,
even at the same order. For example $g=x^2$ with starts $1,x+\alpha x^3$
gives $\mathcal Lf=f'''-6\alpha f'(0)$.

**Why the test matters.** With $g=x^2$ and only a constant start,
the first cell allows $a+bx^2$. For the density $2x$ its best root
error on $[0,h]$ is
$2h^{3/2}\operatorname{dist}_{L^2(0,1)}(x,\operatorname{span}\{1,x^2\})$.
The first cell alone rules out order three.

### A converse for minimal starts

**Proposition.** For the branch above and $\mathcal A\subset H^s$
of dimension $s-1$ containing $1$, the trace test is necessary and
sufficient for root approximation error $O_f(h^s)$ for every
$f\in H^s$ on equal grids. Necessity already follows from this bound
for the $s$ densities $(j+1)x^j$, $0\le j<s$.

**Proof.** Sufficiency follows from the mesh theorem. For necessity let
$U_h=\{v(h\,\cdot):v\in\mathcal N\}$ in $L^2(0,1)$, $h=1/m$.
Only $\mathcal N$ is available in the first cell. Rescaling the assumed
errors gives
$$
 \operatorname{dist}(x^j,U_h)=O(h^{s-j-1/2})\to0,\quad 0\le j<s.
$$
Since $\dim U_h\le s$, approximants to the monomials form a basis
eventually, with uniformly bounded coordinate maps by convergence of
their Gram matrices. Thus $\dim\mathcal N=s$, and every unit vector of
$U_h$ is within $o(1)$ of a polynomial of degree at most $s-1$,
uniformly over the unit sphere.

On this polynomial space
$\|p\|_{2,(0,1/M)}\ge c_s M^{-(s-1/2)}\|p\|_{2,(0,1)}$ for $M\ge1$,
by rescaling the monomial coefficients and equivalence of norms.
Fix an integer $M$ so large that the factor exceeds $2M^{-s}$.
The preceding uniform approximation gives, for all small grid widths,
$$
 \|v\|_{2,(0,h/M)}\ge M^{-s}\|v\|_{2,(0,h)}
 \qquad(v\in\mathcal N).
$$
If the trace test failed, there would be a nonzero $v\in\mathcal N$
with all traces through order $s-1$ zero, since $g$ supplies only the
last trace. Taylor's integral formula gives
$\|v\|_{2,(0,h)}\le C h^s\|v^{(s)}\|_{2,(0,h)}=o(h^s)$.
Iterating the displayed lower bound from one sufficiently small $h$
contradicts this, since restriction to that first cell is injective by
$\dim U_h=\dim\mathcal N=s$. $\square$

## 3. When does the generator pick out a local spline family?

Suppose we want a single $s$-dimensional space of pieces containing
constants, with adjacent pieces matching through derivative $s-2$.
There is a direct test using the right branch. Form
$$
 W_g=\operatorname{span}\{1,g,g',\ldots,g^{(s-2)}\}.
$$
Then the test is
$$
 \boxed{g^{(s-1)}\in W_g.}
$$
Membership means a linear combination with **constant coefficients**
on the whole interval. If it holds, choose $\mathcal N=W_g$ and
$\mathcal A=\mathcal A_g$. The space $W_g$ is the unique possible
common piece space of this dimension.

**Proof.** Write $g^{(s-1)}=b+\sum_{j=0}^{s-2}b_j g^{(j)}$.
Differentiation gives
$$
 L=\partial^s-\sum_{j=0}^{s-2} b_j\partial^{j+1},\qquad
 Lg=0,\qquad L1=0.
$$
The equation implies $g$ is smooth by successive differentiation.
The $s$ members spanning $W_g$ are independent by their distinct
leading powers at zero. They all solve $Lv=0$, so $W_g=\ker L$.
The [local spline proposition](phorogram-null-spaces.md) now gives
the full space of matching pieces and $\mathcal L=L$.

Conversely, suppose the same $s$-dimensional space $W$ containing
constants supplies the pieces for every partition. On $[\epsilon,1]$
the functions $g(x-t)$ for $0\le t<\epsilon$ must belong to the
restriction of $W$, by considering a single knot at $t$. Successive
one-sided finite differences in $t$ at zero show that the restrictions
of $g,\ldots,g^{(s-1)}$ belong as well, by finite-dimensional closedness.
For small enough $\epsilon$ restriction is injective on the finite
span of $W$ and these derivatives, since its $L^2$ Gram matrix in a
basis converges to the full one. Thus $W$ contains $W_g$ and
$g^{(s-1)}$. Dimension forces the stated result. $\square$

### All local order-two choices

For $s=2$ the start is forced to be the constants. Normalize $g'(0)=1$.
The local test becomes $g'=1+\lambda g$, so the entire family is
$$
 g_\lambda(x)=
 \begin{cases}
 x,&\lambda=0,\\
 (e^{\lambda x}-1)/\lambda,&\lambda\ne0.
 \end{cases}
 \qquad \mathcal Lf=f''-\lambda f'.
$$
Our exponential spline is $\lambda=-1$. The continuous linear spline
is $\lambda=0$. Taking $g=\sin x$ still gives order two, but $\cos x$
is outside $\operatorname{span}\{1,\sin x\}$. The residual is
$f''+f-f(0)$, since applying $\partial^2+1$ to the convolution
representation removes the sine kernel and the initial sine term.
The initial value enters everywhere. There is no common two-dimensional
piece space in this example.

### Some local order-three choices

| $g$ | Basis for $\mathcal A$ | Basis for $\mathcal N$ | $\mathcal Lf$ |
|---|---|---|---|
| $x^2/2$ | $1,x$ | $1,x,x^2$ | $f'''$ |
| $1-\cos x$ | $1,\sin x$ | $1,\sin x,\cos x$ | $f'''+f'$ |
| $\cosh x-1$ | $1,\sinh x$ | $1,\sinh x,\cosh x$ | $f'''-f'$ |
| $1-(1+x)e^{-x}$ | $1,xe^{-x}$ | $1,e^{-x},xe^{-x}$ | $f'''+2f''+f'$ |

The reverse construction is often convenient. Choose any monic
constant-coefficient order-$s$ operator killing constants. Solve
$Lg=0$ with initial derivatives $(0,\ldots,0,1)$. Then $\mathcal N=\ker L$
and the derivative start above works. Only the residual changes in the
order-$s$ [knot formula](ordinary-sobolev.md).

See [local spline families at every order](local-spline-families.md)
for the full classification, reflection symmetry and the effect of
requiring successive one-interval spaces to be nested.

## 4. Where this diagnostic stops

If the branch is flat at zero, has a fractional leading power, or
lacks the stated smoothness on the full interval, this test gives no
ordinary integer-order theorem. For example $x^{3/2}$ fails the
right-branch derivative test, while $e^{-1/x}$ extended by zero is
flat. Neither conclusion rules out approximation rates by other
arguments. The [general consistency result](phorograms.md) is weaker
and has separate hypotheses. A two-sided smooth bump also requires
different reasoning, since there is no one-sided onset at the knot.

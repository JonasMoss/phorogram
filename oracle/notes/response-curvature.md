# Sparse exceptional prices for a concave pressure

This lemma applies to the [homogeneous pressure](response-dilation.md)
and the [price comparison](response-window.md). It uses only concavity
and a finite Lipschitz constant on a right neighbourhood of zero.

Let $P(L)=L+(11/3)\log L$, $u(L)=P(L)^{-1/2}$. For an interval
$I$ in the interior of the domain, write $D(I)$ for the diameter of
the union of all supergradients of $F$ over $I$. This bounds the
oscillation of all secant slopes there too.

**Lemma.** There is a deterministic Borel set $E\subset[1,\infty)$ with
$$
 \int_E L^{-1/2}\,dL <\infty
$$
such that for every fixed $C>0$, every $s=o(L)$, along $L\notin E$,
$$
 D\left([u(L)-C(1+|s|)L^{-3/2},u(L)+C(1+|s|)L^{-3/2}]\right)
 =o\left((1+|s|)L^{-1/2}\right).
$$
In particular $|E\cap[M,2M]|=o(\sqrt M)$. The same $E$ works
simultaneously for every bounded tilt and every fixed positive
secant step in the pressure comparison. In fact
$\sqrt{L/((L+vk)(P(L)+s))}$ lies in the displayed interval for
bounded $vk$ with a suitable fixed $C$, by the mean value theorem.

**Proof.** For dyadic $M=2^j$ sufficiently large put
$J_j=[M/2,4M]$. On this interval $-u'\asymp M^{-3/2}$. Pull
the positive curvature measure $-F''$ back by $u$, obtaining a
measure $\nu$ on the large $L$ half-line. Equivalently its mass on
$[a,b]$ is $F'_-(u(b))-F'_+(u(a))$, exactly $D(u([a,b]))$,
including atoms at either endpoint. The measure is finite by the
Lipschitz bound. The masses $m_j=\nu(J_j)$ are summable by bounded
overlap. Choose $\epsilon_j\downarrow0$ so slowly that
$\sum m_j/\epsilon_j<\infty$, for example by taking
$\epsilon_j=1/k$ in successive blocks starting where the remaining
mass is at most $2^{-k}$.

For $L\in[M,2M]$ flag any centred closed interval of radius
$1\le r\le M/2$ with
$$
 \nu([L-r,L+r])>\epsilon_j r/\sqrt M.
$$
Select pairwise disjoint flagged intervals by taking at each step
one of radius at least half the remaining supremum and removing
all intersecting intervals. The process is finite since all lengths
are at least two and the intervals lie in $J_j$. Fivefold dilations
cover all flagged intervals. Take their union clipped to $[M,2M]$
as $E_j$. Its length and number of component intervals are each
$O(\sqrt M\,m_j/\epsilon_j)$ by disjointness and the lower radius
cutoff. Thus $E=\bigcup_j E_j$ has the asserted weighted measure.
For any fixed $C$, choose $r=C'(1+|s|)$ with $C'$ large enough
that the image of $[L-r,L+r]$ contains the interval in the lemma.
Eventually $1\le r\le M/2$ and the unflagged mass bound proves
the claim. This also proves uniformity for $|s|\le o(L)$.

## Sampling by integer sample size

For $w_n=K n^{-\beta}$ with $1/3<\beta<1$ and fixed $K>0$,
$L_n=a\log n+b$, $a=2(\beta-1/3)>0$, $b=-2\log K$.
Then
$$
 \sum_{n\ge2:\ L_n\in E} \frac1{n\sqrt{\log n}}<\infty .
$$
Indeed on each component of $E_j$ of length $d$, the sum of $1/n$
is at most $d/a+1$ by integral comparison. Use the component and
length bounds above and $\log n\asymp M$. The conclusion still
holds for a bounded perturbation of $a\log n+b$ by enlarging each
component by a fixed length. In particular the excluded sample sizes
have logarithmic density zero. This is a statement about the frequency
of exclusions, without any probability distribution on $n$.

## Why the qualification matters

Concavity alone cannot make the estimate pointwise, even with an even
pressure differentiable at zero. Put $u_j=2^{-j}$ and consider
$$
 F_*(x)=\tfrac32-x^2-\sum_{j\ge1}u_j(|x|-u_j)_+ .
$$
This is Lipschitz on $[-1,1]$, even and concave, with
$F_*(x)=3/2+O(x^2)$. At $u_j$ the slope drops by $u_j$.
For $L_j$ solving $u(L_j)=u_j$, every $L$ within a sufficiently
small fixed distance of $L_j$ sees that jump at radius $L^{-3/2}$.
Consequently the estimate fails there even for $s=0$. Under
$L_n=a\log n+b$ these fixed-length windows contain whole intervals
of integers with a fixed positive relative width, so an exclusion
of natural density zero need not suffice. This example concerns
the analytic assumptions only. It gives no counterexample for the
Brownian variational problem.

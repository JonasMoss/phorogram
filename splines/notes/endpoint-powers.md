# Endpoint powers in phorogram density estimation

See [phorograms relative to a beta weight](weighted-phorograms.md)
for the multiplicative alternative and when to use it.

[Phorogram spaces](phorograms.md) · [Fixed designs](phorogram-null-spaces.md) ·
[Sobolev bounds and inverse inequality](fractional-phorograms.md) ·
[Exact histogram check](../sim/endpoint_power_check.R)

We work on $[0,1]$ with ordinary integrated squared error in $dx$.
Write $d_0(x)=x$ and $d_1(x)=1-x$. The main example is
$$
 f(x)=a x^{-\alpha}+b(1-x)^{-\gamma}+g(x),
 \qquad 0<\alpha,\gamma<1/2.
$$
We only require the sum to be a density. Regularity will be imposed on
$g$. A fixed exponent gives a linear direction. A free exponent gives a
union of linear spaces. Both endpoints can be treated at once.

## 1. What goes wrong with ordinary least squares?

Keep the regular initial functions and **add** the edge terms. Dropping
a function needed for the initial traces may destroy approximation of
the regular remainder. Write $V$ for the original regular space, $P$
for its orthogonal projection and $W=V+\operatorname{span}\{\phi\}$
for one additional direction. With $R=(I-P)\phi\ne0$,
$$
 \operatorname{dist}(f,W)^2
 =\|(I-P)f\|_2^2-\frac{|\langle f,R\rangle|^2}{\|R\|_2^2},
 \qquad
 \widetilde f_W=\widetilde f_V+R\frac{P_nR}{\|R\|_2^2}.
$$
Here $P_n$ means sample averaging. The left identity is an approximation
gain. The right identity requires a separate second-moment check.
Every function of $V$ is bounded on a fixed grid, so the raw MISE is
finite exactly when $\int f\phi^2<\infty$, assuming $f,\phi\in L^2$.
The corresponding condition for a finite list is the same test for each
direction, by equivalence of norms in finite dimension.

For $\phi=x^{-\alpha}$ and $f(x)\asymp x^{-\delta}$ at zero the test
is $2\alpha+\delta<1$. In particular when the fitted pole is the true
one, $\delta=\alpha$.

| True power $x^{-\alpha}$ near zero | Consequence |
|---|---|
| $0<\alpha<1/3$ | Ordinary raw MISE is finite. |
| $1/3\le\alpha<1/2$ | The target and pole are in $L^2$, but ordinary raw MISE with the pole is infinite on every fixed grid. |
| $1/2\le\alpha<1$ | The density can be integrable but lies outside the present $L^2$ model. |
| $\alpha\ge1$ | A nonzero positive leading pure power cannot be a density there. |

The equality cases at $1/3$ and $1/2$ diverge logarithmically.
The raw-risk failure does not by itself prove infinite risk after
projection. For the exact model $f_\alpha=(1-\alpha)x^{-\alpha}$
even a two-dimensional fit in $\operatorname{span}\{1,x^{-\alpha}\}$
suffers the raw failure. Bounded observations of a test function avoid
it. For example in $f=(1-a)+a f_\alpha$ the mean is
$1/2-a\alpha/[2(2-\alpha)]$, so the sample mean alone gives an
unbiased estimate of $a$ with $O(1/n)$ MISE for every fixed
$0<\alpha<1/2$.

## 2. A theorem with a regular remainder

**Base space.** Use ordinary histograms ($s=1$, $\mathcal L=D$), or
the smooth one-sided class of the [fixed-design theorem](phorogram-null-spaces.md)
of integer order $s\ge2$. In the latter case the right branch of $G$
is $C^s$, has zero derivatives at zero through order $s-2$ and
$G^{(s-1)}(0)\ne0$. The original $(s-1)$-dimensional initial space
in $H^s$ contains constants and its traces of orders $0,\ldots,s-2$
at zero form an isomorphism. Use the residual operator $\mathcal L$
of that regular space, including the zero knot.

**Endpoint class.** Fix a finite bound $p$ on the number of powers per
end and a compact set
$$
 B\subset(-1/2,s-1/2)\setminus\{0,1,\ldots,s-1\}.
$$
Allow
$$
 f=g+u,\qquad u=\sum_{e=0}^1\sum_{j=1}^{p_e}
       a_{ej}\,d_e^{\beta_{ej}},\qquad
 p_e\le p,\quad \beta_{ej}\in B .
$$
The exponents may be unknown and there is no minimum separation.
Combine exact duplicates. Coefficients can have either sign.
The same statement allows a block
$d_e^\beta\sum_{j=0}^{l-1}a_j(\log d_e)^j$ counting as $l$ terms.
The proof uses derivatives in $\beta$ for these blocks.
Only the density $f$ is assumed observed through i.i.d. samples.

**Theorem (deterministic knots).** There is an estimator $F_n$ in the
regular space plus the permitted edge terms, using bounded sample
averages for each fixed mesh, with the following properties.

1. For deterministic quasi-uniform partitions into $m$ intervals, any
   $0<t\le s$ and $g\in H^t$,
   $$
   \mathbb E\|F_n-f\|_2^2
   \le C\left[m^{-2t}(1+\|g\|_{H^t}^2)+m/n\right].
   \tag{1}
   $$
   Thus $m\asymp n^{1/(2t+1)}$ gives $O(n^{-2t/(2t+1)})$ on bounded
   remainder balls. The constants may depend on $B,p$, the base
   space, $t$ and the mesh ratio. The assertion is for sufficiently
   fine grids. With a fixed dictionary the additive 1 in the bias
   bound is unnecessary.
2. Fix $g\in H^s$ and a continuous strictly positive intensity $q$.
   Take $r=n^{1/(2s+1)}$, $m=\max(1,\operatorname{round}(r\int q))$
   and equal-$q$-mass intervals. For $C_s=\int_0^1(B_s(z)/s!)^2\,dz$
   with $B_s$ the Bernoulli polynomial,
   $$
   \boxed{\displaystyle
   r^{2s}\mathbb E\|F_n-f\|_2^2 \longrightarrow
      \int_0^1\!\left\{
        C_s|\mathcal Lg|^2 q^{-2s}+f q
      \right\}\,dx .}
   \tag{2}
   $$
   The leading approximation constant is also the best possible
   for the stated enlarged spaces on these deterministic grids.
   The fitted exponent need not be consistent for this conclusion.
3. With a **fixed finite dictionary of distinct pure powers**, ordinary
   empirical least squares in the enlarged space has the same limit
   (2) whenever every $\int f d_e^{2\beta}$ for the dictionary is finite.
   Otherwise its raw MISE is infinite. In all finite-risk statements,
   projection onto all $L^2$ densities preserves the upper bounds.
   Equation (2) is for the raw estimator.

The formal minimizing intensity of (2) is
$$
 q_*=\left(2s C_s|\mathcal L g|^2/f\right)^{1/(2s+1)} .
$$
As in the base theorem the value is an infimum over fixed positive
continuous designs, obtained by clipping and approximation. Zeros and
infinities are interpreted by limits. This does not justify substituting
an arbitrary unbounded or data-dependent grid in (2). For approximation
alone and fixed span count the normalized density is instead proportional
to $|\mathcal Lg|^{2/(2s+1)}$ if this has positive integral.

For example, with a fitted pole $a x^{-\alpha}$ and a bounded remainder
whose $\mathcal Lg$ tends to a nonzero finite value at zero,
$q_*(x)\asymp x^{\alpha/(2s+1)}$. Once the pole is represented globally,
the leading statistical allocation can **decrease** toward the pole.
The usual full-density derivative formula would give a very different
prescription.

## 3. Construction

Write $h$ for the maximum interval length. Put $H_e$ equal to the width
of the cell at endpoint $e$. Choose a fixed nonnegative, nonzero smooth
bump $b$ supported inside $(1/2,1)$ and let $\psi=b^{(s)}$.
It annihilates polynomials through degree $s-1$. For $i=0,\ldots,2p-1$
form tests
$$
 \psi_{ei}(x)=H_e^{-1/2}\psi(2^i d_e(x)/H_e),\qquad
 w_{ei}=(I-P)\psi_{ei}.
$$
Let $M(v)$ be the vector of integrals $\langle w_{ei},v\rangle$.
The subtraction kills the entire regular space exactly. For ordinary
polynomial splines the subtraction is zero since each test already
annihilates the polynomial piece on the edge cell. For histograms one
may use a bounded two-bin difference in place of the bump derivative
if its power moment never vanishes on $B$.

Fit $\widehat u$ in the allowed endpoint class by least Euclidean
distance of $M(u)$ to the bounded data vector $Y=(P_n w_{ei})$.
For a fixed dictionary this is a small linear least-squares problem.
For unknown powers use any measurable fit within $h^{s+1}$ of the
infimum in **norm**. For existence, enumerate a countable dense subset
of the parameter space and take the first satisfactory fit. This is
a theoretical construction and makes no computational speed claim.
Return
$$
 F_n=\widetilde f_V+(I-P)\widehat u .
$$
Thus the edge term only corrects what the original regular fit cannot
represent. Its integral is zero since $1\in V$. In particular $F_n$
has mass one. For a density use the usual $L^2$ projection
$(F_n-\lambda)_+$ with mass one.

## 4. Proof

All constants below are uniform over quasi-uniform grids of bounded
mesh ratio, except where a fixed intensity is specified. We use the
base [approximation and inverse inequalities](fractional-phorograms.md)
$$
 \|(I-P)v\|_2\le C h^t\|v\|_{H^t},\quad
 \|z\|_\infty\le C h^{-1/2}\|z\|_2\quad(z\in V).
 \tag{3}
$$
In particular $\|w_{ei}\|_2\le C$ and $\|w_{ei}\|_\infty\le C h^{-1/2}$.
The constants for the normalized tests depend on $p$.

### A. Two localization facts for the regular space

First, $\|P\psi_{ei}\|_2=o(1)$. For histograms this is immediate.
Otherwise use $T$ from the fixed-design theorem, so
$V=\mathcal A+TS_0$ with $S_0$ the degree-$(s-1)$ spline space having
zero initial traces through order $s-2$. For $\|v\|_2=1$,
$$
 T^{-1}v=z+\sum_{j=0}^{s-2}\eta_j T^{-1}a_j,\quad z\in S_0,
 \qquad |\eta_j|\le C h^{-j-1/2}.
$$
Here $a_j$ is the unit trace basis of $\mathcal A$ and
$T^{-1}a_j\in H^{j+1}$, by the first-cell and integration arguments
of the base theorem. On the test cell each such function is within
$O(h^{j+1})$ in $L^2$ of its Taylor polynomial of degree $j$, by
integrating its highest derivative. The spline and these polynomials
pair to zero with the test. The remaining pairing is $O(\sqrt h)$.
Also $(I-T^{-1})^*\psi_{ei}\to0$ in norm by compactness since the
bounded tests shrink to the endpoints and converge weakly to zero.
Taking the supremum over $v$ proves the claim.

Second, for the fixed designs in (2), let $E=(I-P)g$, $g\in H^s$.
For any fixed $A>0$,
$$
 \|E\|_{L^2([0,Ah]\cup[1-Ah,1])}=o(h^s).
 \tag{4}
$$
Here are details of how the base theorem localizes. The scaled errors
$r^s E$ are bounded and weakly null by (3), orthogonality and density
of smooth functions. Hence $(T^{-1}-I)E=o(h^s)$ in norm. As in the
lower bound of the [fixed-design proof](phorogram-null-spaces.md),
write $g=a_g+Tu$ and $Pg=a+Tz$ with $u^{(s)}=\mathcal L g$,
$z\in S_0$. There is a full polynomial spline $b_h$ on the grid with
$\|T^{-1}(a-a_g)-b_h\|_2=O(h^{s+1/2})$ by the initial trace estimates.
Consequently $E=u-z-b_h+o_{L^2}(h^s)$. For histograms take $u=g$
and $z=Pg$, $b_h=0$. Restrict to the union of whole cells inside
$[\delta,1-\delta]$ for fixed $\delta>0$. The polynomial lower bound
on this subgrid is
$$
 \liminf r^{2s}\|E\|_{L^2([\delta,1-\delta])}^2
 \ge C_s\int_\delta^{1-\delta}|u^{(s)}|^2 q^{-2s}.
$$
Indeed the continuous-intensity Bernoulli residual proof applies on
these consecutive cells with the same uniform adjacent width ratios,
and its two outer boundary terms still vanish. Smooth approximation
of $u$ on the full interval extends it to $H^s$ by (3) for ordinary
splines, restricting the approximants. Subtract from the full bias
limit and send $\delta$ to zero to get (4). In particular
$M(g)=o(h^s)$ since $M(g)$ pairs the localized tests with $E$.

### B. Uniform stability for unknown and colliding powers

For any difference $v$ of two allowed edge sums we claim
$$
 \|(I-P)v\|_2\le C |M(v)| .
 \tag{5}
$$
Here and below $|\cdot|$ denotes Euclidean norm. The reverse inequality
up to a constant follows from the bounded $L^2$ norms of the tests.

Normalize each edge power as
$F_{e,\beta}=H_e^{-1/2}(d_e/H_e)^\beta$.
Write $R_{e,\beta}=(I-P)F_{e,\beta}$. For every fixed $j\le 2p$
the $L^2$ norms of $\partial_\beta^j R_{e,\beta}$ are uniformly bounded
for $\beta$ in the convex hull of $B$. To see this, split
$\partial_\beta^j F_{e,\beta}$ by a smooth cutoff at distance $A H_e$
from the endpoint, equal to one up to $A H_e$ and zero beyond $2 A H_e$
for the near part. For fixed $A\ge2$ this part has bounded $L^2$ norm
by scaling. The far part has projection error at most
$$
 C A^{\max B+1/2-s}(1+\log A)^j
 \tag{6}
$$
for $A H_e$ sufficiently small. Indeed its $H^s$ norm times $h^s$
has this bound. On the cutoff transition this follows by rescaling,
and beyond it integrate the squared $s$th derivative, bounded in
scaled coordinates by $C y^{2\beta-2s}(1+\log y)^{2j}$. Lower
derivatives are controlled by the top one by integration from the
endpoint where the far part vanishes. Apply (3). The bound tends to
zero with $A$ since $\max B<s-1/2$.

For the moment columns of $F_{e,\beta}$ the near part pairs with the
unprojected tests up to $o(1)$ for fixed $A$ by part A. It pairs to
zero with unprojected tests at the opposite edge. The far contribution
is arbitrarily small by (6). Sending $h\to0$ and then $A\to\infty$
therefore gives convergence, including derivatives in $\beta$ through
order $2p-1$, to columns supported in the matching edge block with entries
$$
 c(\beta)z(\beta)^i,\quad z(\beta)=2^{-(1+\beta)},\qquad
 c(\beta)=\int \psi(y)y^\beta\,dy
 =(-1)^s\beta(\beta-1)\cdots(\beta-s+1)\int b(y)y^{\beta-s}\,dy.
$$
In particular $c$ never vanishes on $B$.

On each edge order the at most $2p$ powers in the difference. Replace
their columns by successive Newton divided differences on the first
one, first two, and so on, taking derivatives divided by factorials
at repeated nodes. This is an invertible basis change for distinct
nodes and gives the corresponding power and log span at collisions.
Normalization by $H_e$ also preserves these spans. Divided differences
are continuous at collisions and bounded by the corresponding supremum
derivative divided by its factorial, by iterating the fundamental
theorem of calculus (also for $L^2$-valued functions). Thus the residual
columns remain bounded and the moment columns converge uniformly after
this change of basis. For $l$ columns on one edge the limiting determinant
of the first $l$ rows is
$$
 \prod_{j=1}^l c(\beta_j)
 \prod_{i<j}\frac{z(\beta_j)-z(\beta_i)}{\beta_j-\beta_i}.
$$
This follows by dividing the ordinary Vandermonde determinant by the
node differences. The quotients extend to $z'(\beta_i)\ne0$. The
determinants stay bounded away from zero by compactness, including
when exponents approach one another. The two edge blocks have disjoint
limiting rows. Hence the coefficients in this basis have norm at most
$C|M(v)|$, proving (5). This controls the reconstructed function even
if the original power coefficients are very poorly conditioned.

Moreover for the sharp designs, uniformly on these divided-difference
columns $R$ of the residuals,
$|\langle E,R\rangle|=o(h^s)$. For a near part this follows from
(4) and orthogonality to $V$, for a far part from (6) and
$\|E\|_2=O(h^s)$. The same estimates on derivatives give the assertion
for divided differences. Thus
$$
 |\langle E,(I-P)v\rangle|
 \le o(h^s)|M(v)|\le o(h^s)\|(I-P)v\|_2 .
$$
Completing the square shows that the best enlarged-space squared error
is between $\|E\|_2^2-o(h^{2s})$ and $\|E\|_2^2$, including for the
union over exponents.

### C. The estimator

By comparison with the true edge sum and (5),
$$
 \|(I-P)(\widehat u-u)\|_2
 \le C\left(2|Y-\mathbb EY|+2|M(g)|+h^{s+1}\right).
$$
For a fixed dictionary take exact least squares and omit the last term.
For arbitrary densities,
$\mathbb E|Y-\mathbb EY|^2\le C/(nh)$ by (3). For a fixed density it
is $o(1/(nh))$ because $h|w_{ei}|^2$ is uniformly bounded with
Lebesgue integral $O(h)$, so truncating $f$ and then removing the
truncation proves $h\int f|w_{ei}|^2\to0$.
Also $|M(g)|\le C h^t\|g\|_{H^t}$ by (3), with $o(h^s)$ in (2).

The exact orthogonal decomposition is
$$
 \|F_n-f\|_2^2
 =\|\widetilde f_V-P f\|_2^2+
   \|E-(I-P)(\widehat u-u)\|_2^2 .
$$
The first expectation is at most $C/(nh)$ by (3). Its sharp limit
after scaling is $\int f q$. The base variance trace proof extends
from continuous weights to $L^1$ weights since the regular projection
diagonal divided by $r$ is uniformly bounded by (3), and
$\|Pf\|_2^2/r\to0$. The second term now gives (1) and (2) by
Cauchy–Schwarz and the base bias expansion. No independence between
the two fits is required.

### D. Ordinary least squares with a fixed power dictionary

Take a fixed list of distinct exponents at each end. The normalized
residuals $R_{e,\beta}$ have Gram matrices bounded below by part B,
since the moment matrix for this fixed list has full limiting column
rank. It suffices to show $h\int f R_{e,\beta}^2\to0$ for each term.
We record the useful bounds for $\phi=d_e^\beta$,
$$
 \|P\phi\|_\infty\le C h^\beta\quad(\beta<0),\qquad
 \|(I-P)\phi\|_\infty\le C h^\beta\quad(\beta>0).
$$
Indeed part B gives $\|(I-P)\phi\|_2\le C h^{\beta+1/2}$ on every
quasi-uniform mesh. On nested grids differing by a factor of about two,
the difference of projections has sup norm $O(h^\beta)$ by (3).
For $\beta>0$ repeatedly bisect and sum the geometric series toward
the $L^2$ limit $\phi$. For $\beta<0$ sum from a bounded-size coarsening
to the given grid, using nested subsets of knots obtained by recursively
halving blocks of consecutive cells by count. Their mesh ratios stay
bounded. The coarse projection is bounded by (3).

For $\beta>0$ this makes $hR_{e,\beta}^2$ uniformly bounded with
Lebesgue integral $O(h)$ and truncation applies as before. For
$\beta<0$ it is uniformly bounded outside $d_e<h$. Inside that strip
its integral against $f$ is at most
$$
 C\int_{d_e<h} f + C h^{-2\beta}\int_{d_e<h} f d_e^{2\beta}=o(1)
$$
under the stated moment condition. The extra trace is therefore $o(r)$.
Use the enlarged-space bias result of part B and the fixed-space risk
identity. This completes the proof. $\square$

## 5. What kind of smoothness does this describe?

**An example beyond a single power.** For $0<\alpha<1/2$ and
$A\in C^s[0,1]$,
$$
 x^{-\alpha} A(x)
  =\sum_{j=0}^{s-1}\frac{A^{(j)}(0)}{j!}x^{j-\alpha}+g(x),
 \qquad g\in H^s.
$$
Indeed the $j$th derivative of the Taylor remainder of $A$ is
$O(x^{s-j})$ for $j\le s$. Leibniz's formula gives
$g^{(l)}(x)=O(x^{s-l-\alpha})$ for $l\le s$, square integrable even
at the top order. All displayed exponents lie in the allowed range.
Reflection gives the same statement at one. A partition of unity lets
us apply it at both ends, for example to
$x^{-\alpha}(1-x)^{-\gamma}A(x)$. Multiplying each extracted power
by a cutoff equal to one at its own end only adds a smooth difference.
An unknown common $\alpha$ can be handled by restricting the candidate
exponents to this linked list. The proof still applies to differences
in the smaller class.

For example, an order-three approximation to $x^{-0.4}A(x)$ can require
the three powers $x^{-0.4},x^{0.6},x^{1.6}$ before its remainder is in
$H^3$. Keeping only the most visible divergence can leave a rough cusp.
The original density with $A(0)\ne0$ has Sobolev threshold $0.1$.
In general $x^{-\alpha}\in H^t$ exactly for $0\le t<1/2-\alpha$.
For $0<t<1$ substitute $y=xz$ in the fractional squared seminorm on
$0<y<x<1$. It becomes a constant times
$$
 \int_0^1 x^{-2\alpha-2t}\,dx
 \int_0^1\frac{(1-z^{-\alpha})^2}{(1-z)^{1+2t}}\,dz.
$$
The second integral is positive and finite, giving the threshold.
Higher orders are excluded by nesting. This explains why measuring
smoothness on the whole density and on the remainder give different
answers.

**Boundaries of the theorem.** For $\beta>s-1/2$ the pure power
already belongs to $H^s$ and can be absorbed into $g$. Adding such a
smooth term as an extra fitted direction can change the leading bias.
The critical noninteger power $\beta=s-1/2$ has a logarithmically
divergent squared $s$th derivative. It is outside this proof, as are
limits through the excluded integer powers, arbitrary numbers of terms,
and learned knot designs. The original base theorem covers regular
integer powers in the remainder. The unknown-power construction here
is a theoretical existence and stability result for the function,
without uniform identification of separate exponents and coefficients.

## 6. An exact histogram check

Take $f(x)=0.3x^{-0.4}+x$, $h=1/m$ and $n=m^3$. Enlarge ordinary
histograms by the known first term's shape $\phi=x^{-0.4}$. Use the
bounded contrast
$$
 w=h^{-1/2}(\mathbf1_{[0,h/2)}-\mathbf1_{[h/2,h)}),\qquad
 F_n=\widetilde f_V+(I-P)\phi\ \frac{P_n w}{\langle w,\phi\rangle}.
$$
Its extra sample variance in integrated loss is exactly
$\|(I-P)\phi\|_2^2\operatorname{Var}_f(w(X))/(n\langle w,\phi\rangle^2)$.
The regular bias term in (2) is $1/12$ since $g=x$. The regular variance
term is $1$. The [calculation](../sim/endpoint_power_check.R) uses exact
cell integrals, without generating data.

| $m$ | $m^2$ times total squared bias | $m^2$ times regular variance | $m^2$ times extra variance | $m^2$ times MISE |
|---:|---:|---:|---:|---:|
| 8 | 0.114842 | 0.871228 | 1.176136 | 2.162206 |
| 64 | 0.086972 | 0.983262 | 0.323731 | 1.393965 |
| 512 | 0.083772 | 0.997850 | 0.092983 | 1.174605 |
| 4,096 | 0.083387 | 0.999727 | 0.026721 | 1.109835 |
| 524,288 | 0.083334 | 0.999998 | 0.001454 | 1.084786 |
| Limit | 0.083333 | 1 | 0 | 1.083333 |

For an unknown single pole the contrast on $[0,h/2]$ with the same
amplitude has pole moment $2^{\alpha-1}$ times the first one. This
explains the use of two tests. Fitting the pair of moments avoids
dividing by an empirical contrast near zero. The table checks only
the fixed-pole raw estimator. Its extra variance can be substantial
at finite resolution, despite vanishing in the scaled limit.

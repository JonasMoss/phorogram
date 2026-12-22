# A count plug-in theorem for one-sided phorograms

[Ordinary theory](ordinary-sobolev.md) · [Residual operator](phorogram-null-spaces.md) ·
[Spline pilots](spline-knots.md) · [Histogram pilot](fancy-histogram.md)

Fix the generator and the initial space. The sharp design calculation
uses $f\in H^s$. **One extra Sobolev derivative suffices to learn the
design from counts.** The extra derivative is a sufficient condition
for this pilot. We make no necessity claim.

## Theorem

Use the order-$s$ class of [Theorem 3](ordinary-sobolev.md) on $[0,1]$,
including histograms. For every fixed density $f\in H^{s+1}(0,1)$ the
construction below gives, with $D=\mathcal L f$ and $r=n^{1/(2s+1)}$,
$$
 \boxed{\displaystyle
 r^{2s}\|\widehat f-f\|_2^2
 \ \longrightarrow\
 \mathcal C_f=\frac{2s+1}{2s}
 \int_0^1(2sC_s D^2)^{1/(2s+1)}f^{2s/(2s+1)}\,dx
 \quad\text{in } L^1 .}
$$
This holds both for the raw empirical least-squares fit and for its
$L^2$ projection onto all densities, using the full sample throughout.
Here $C_s=\int_0^1(B_s(z)/s!)^2\,dz$ with $B_s$ the Bernoulli polynomial.
The limit is the infimum of the fixed continuous positive intensity
limits. A zero limit gives an additive statement.

The realized number of intervals per unit length divided by $r$,
denoted by $Q$, satisfies
$$
 \mathbb E\int_{\{f>0\}} f|Q-a_f|\to0,\qquad
 a_f=\left(2sC_sD^2/f\right)^{1/(2s+1)}\quad(f>0).
$$
If $\min f>0$, the count divided by $r$ converges in $L^1$ to
$\int a_f$. When this integral is positive the empirical distribution
of left endpoints then converges weakly in probability to the normalized
knot density. No positive lower bound on $f$ is needed for the risk.

## Construction

Take $B=\lceil n^{1/(2s+3)}\rceil$ equal pilot blocks and
$L=\log(en)$. Write $\langle v\rangle_I=|I|^{-1}\int_I v$.

1. **Estimate the residual.** Split each block into $s+1$ equal bins.
   Find the polynomial of degree at most $s$ on that block whose bin
   averages equal the observed histogram heights. Write $p$ for these
   piecewise polynomials and $\widehat f_I=N_I/(n|I|)$ for the block
   height. Form $\widehat D$ by the prescription below.
2. **Allocate intervals.** Compute
   $$
   q_I=\operatorname{clip}_{[1/L,L]}\!\left[
      \left(\frac{2sC_s\langle\widehat D^2\rangle_I}
      {\widehat f_I}\right)^{1/(2s+1)}\right],\qquad
   k_I=\lceil r|I|q_I\rceil .
   $$
   Clip the root. Use $L$ for a positive numerator over zero and
   $1/L$ for zero numerator, including $0/0$. Divide $I$ into $k_I$
   equal intervals. These are exactly the equal-mass cells of the
   rounded field $Q_I=k_I/(r|I|)$.
3. **Fit once.** Use all observations for the empirical projection on
   the resulting space. Apply the density projection if desired.

**Ordinary splines, including histograms.** There is no need to solve
for the polynomial. If $d=|I|/(s+1)$ and $Y_0,\ldots,Y_s$ are the bin
heights in order, then throughout the block
$$
 \widehat D_I=d^{-s}\sum_{j=0}^s(-1)^{s-j}\binom{s}{j}Y_j .
$$
Indeed averaging a polynomial over a moving bin preserves its leading
coefficient. Its $s$th forward difference with step $d$ equals $d^s$
times its $s$th derivative. For histograms this gives the slope
$(Y_1-Y_0)/d$. For linear splines it gives the curvature
$(Y_2-2Y_1+Y_0)/d^2$.

**General generator.** Let
$g=p^{(s)}$ taken **inside** blocks, and use the first polynomial's
derivatives at zero through order $s-1$ as the estimated initial
traces. Equivalently define the continuous Sobolev pilot
$$
 w(x)=\sum_{j=0}^{s-1} p^{(j)}(0+)x^j/j!+J^s g(x),
 \qquad Jg(x)=\int_0^x g(t)\,dt,\qquad \widehat D=\mathcal L w .
$$
Thus no jumps of the separate polynomial fits are differentiated.
For ordinary splines $\widehat D=g$. For a general generator one can
compute $\widehat D=T^{-1}(g-p_w^{(s)})$, where $p_w$ is the element
of the no-interior-knot space matching the initial traces and
$T=I+(G^{(s)}/c)*$ as in the [residual formula](phorogram-null-spaces.md).
This is a known linear operator on count summaries. The block energies
are quadratic forms in those summaries. A nonlocal operator may require
more computation than ordinary differences. The result concerns exact
evaluation.

## Proof

### 1. Count accuracy

Let $h=1/B$. The bin-average map on degree-$s$ polynomials is invertible.
If all averages vanish, an antiderivative takes the same value at
$s+2$ distinct endpoints and hence is constant. On the unit block the
inverse is bounded in every fixed derivative norm by finite dimensionality.
Rescaling costs $h^{-j}$ for derivative $j$.

For the population bin averages subtract the degree-$s$ Taylor
polynomial at the left of each block $I$. The integral remainder and
Cauchy–Schwarz bound the sup error in derivative $j\le s$ by
$C h^{s+1/2-j}\|f^{(s+1)}\|_{2,I}$. The inverse map applied to the
remainder averages satisfies the same bound. In particular, squaring
the top derivative error, integrating and summing gives an $O(h)$
root error. The initial trace errors for $j<s$ are $O(h^{3/2})$.

Since $f$ is bounded, Bernstein's inequality over all bins gives height
errors $O(\sqrt{B\log(en)/n})$ outside an event of probability
$O(n^{-M})$ for any fixed $M$, with constants depending on $M$.
The linear Bernstein term is smaller. Hence on the good event,
$$
 \|w-f\|_{H^s}+\|\widehat D-D\|_2
 =O(\delta_n),\qquad
 \delta_n=B^{-1}+\sqrt{B^{2s+1}\log(en)/n}.
$$
Here the first norm is controlled by the initial traces and the top
derivative, and $\mathcal L:H^s\to L^2$ is bounded. The same estimates
give $\max_I|\widehat f_I-\langle f\rangle_I|=O(\delta_n)$ and
$\|\widehat D^2-D^2\|_1=O(\delta_n)$. In particular $\delta_n$ beats
every inverse power of $\log(en)$. The balance of the two polynomial
orders explains the exponent $1/(2s+3)$.

### 2. The estimated allocation has optimal cost

For a block field $z$ put
$$
 J_f(z)=\int(C_sD^2 z^{-2s}+fz).
$$
Over $1/L\le z\le L$, replacing the two block coefficients
$\langle D^2\rangle_I,\langle f\rangle_I$ by their estimates changes
this cost uniformly by $O((L^{2s}+L)\delta_n)=o(1)$. The formula for
$q_I$ minimizes the estimated integrand separately on every block.
Rounding up only decreases the bias term and raises the variance term
by at most $B/r$. Every fixed continuous positive intensity can be
approximated uniformly by admissible block values. Comparing to each
such intensity and then taking their infimum proves, uniformly on good
outcomes,
$$
 J_f(Q)\to\mathcal C_f. \tag{1}
$$
This argument uses the **mean of the square** of the residual. The
square of its mean could miss variation inside a block. Even with
$f\in H^{s+1}$ the general residual need only belong to $L^2$.

### 3. From the cost to actual approximation error

Write $\bar D$ for the block means of $D$. The key estimate is
$$
 \int |D-\bar D|^2 Q^{-2s}=o(1). \tag{2}
$$
On $Q\ge\eta$ use $\eta^{-2s}\|D-\bar D\|_2^2\to0$ for fixed
$\eta>0$. On the other blocks the weighted error is at most the
weighted second moment of $D$. Raising $Q$ to at least $2\eta$ costs
at most $2\eta$ in variance. Since the raised field has cost at least
$\mathcal C_f$,
$$
 (1-2^{-2s})C_s\int_{\{Q<\eta\}}D^2 Q^{-2s}
 \le J_f(Q)-\mathcal C_f+2\eta .
$$
Send $\eta$ to zero. This avoids imposing a rate on block approximation
of the nonlocal residual.

We give the approximation details for this vanishing floor. Write
$f=p_f+Tu$ with $u=J^s D$ and $p_f$ in every candidate space. For
histograms use $T=I$ and $p_f=f(0)$. Let $S_0$ be the degree-$(s-1)$
maximally smooth polynomial splines on this grid with zero initial
derivatives through $s-2$ (no conditions for $s=1$). Then $TS_0\subset V$.

On each block of cell width $d=1/(rQ_I)$, a function $v\in H^s$ can
be approximated by these splines with matching endpoint derivatives
through $s-2$ and error at most $C d^s\|v^{(s)}\|_{2,I}$ in $L^2(I)$.
Indeed group the cells into runs of $s$ to $2s-1$ cells, possible
eventually since $r/(BL)\to\infty$. Start each run with the Taylor
polynomial of degree $s-1$ at its left edge. Correct the right jets
using truncated powers of degree $s-1$ at the last $s-1$ interior
knots. The scaled jet matrix consists of powers $1,\ldots,s-1$ of
distinct nonzero distances, up to row factors, so is invertible.
The integral Taylor remainder bounds each required jet of order $j$
by $C d^{s-j-1/2}\|v^{(s)}\|_{2,\mathrm{run}}$. Rescaling gives the
claimed error including the correction. Join the runs and sum squares.
For $s=1$ use cell averages. Applied to $J^s(D-\bar D)$, (2) makes
the scaled error $o(1)$.

For $J^s\bar D$ use on each cell with left endpoint $x_i$ the residual
$$
 b(x)=\bar D_I d^s B_s((x-x_i)/d)/s!.
$$
Subtracting it leaves a spline on the block. Repair the endpoint jets
at both ends by the same truncated powers, reflected at the left end.
The squared scaled repair cost is at most
$C(B/r)L^{2s+1}\|\bar D\|_2^2=o(1)$, by summing
$C r^{2s}|\bar D_I|^2 d^{2s+1}$ over blocks. Thus a spline in $S_0$
has residual $b+o_{L^2}(r^{-s})$ for $u$. Its leading squared cost is
$$
 r^{2s}\|b\|^2=C_s\int\bar D^2 Q^{-2s}
 = C_s\int D^2 Q^{-2s}+o(1)
$$
by (2) and block orthogonality. The functions $r^s b$ are bounded in
$L^2$ and weakly null since they have zero cell means and the mesh
vanishes. Compactness of $T-I$ therefore preserves this residual up to
$o_{L^2}(r^{-s})$. This proves the desired upper bound in $V$.

For the lower bound use the [fixed-floor argument](sobolev-oracle.md),
equations (6)–(9). Its deterministic estimates apply unchanged here.
Indeed $1/L\le Q\le2L$, $L/\sqrt B\to0$ and $(B/r)L^a\to0$ for
every fixed $a$. Neither the number of grids nor the old level schedule
enters these estimates. Explicitly, refine each cell into
$\lceil\eta/Q\rceil$ equal parts. This increases the scaled variance
trace by at most $\eta\|f\|_\infty$, reduces bias and gives a fixed
floor $\eta$. Apply the fixed-floor expansion and then let $\eta\downarrow0$.
Writing $P=P_V$ and $K_V=\sum e_j^2$ in an orthonormal basis, we have
uniformly on the good event
$$
 r^{2s}\|(I-P)f\|^2+r^{-1}\int f K_V\to\mathcal C_f . \tag{3}
$$
Here the trace term is $\int fQ+o(1)$ by (6) of that proof. This also
shows the upper bound was sharp.

### 4. Reusing the observations

All possible grids are specified by the $B$ integer counts $k_I$.
Their log cardinality is $O(B\log(en))$. The inverse bound in the
[ordinary oracle proof](sobolev-oracle.md) gives $\sup K_V\le
D_n=C r L^a$ for some fixed $a$. For a deterministic weight $0\le b_0\le1$
let $M$ be the matrix of multiplication by $b_0$ compressed to $V$.
Apply the [full-sample sampling lemma](spline-knots.md) to the centered
basis vector multiplied by $M^{1/2}$. The contraction preserves the
bounds on vector norm and covariance operator. With
$t=C_{M_0} B\log(en)$ (constant chosen for the desired failure exponent),
the bound on the deviation of $n\|\sqrt{b_0}(\widetilde f-Pf)\|^2$
from its deterministic-grid expectation is
$$
 O\big(\sqrt{D_n t}+D_n t/\sqrt n\big)=o(r)
$$
simultaneously over grids, except with probability $O(n^{-M_0})$
for any prescribed $M_0$. Indeed $B/r$ and $B/\sqrt n$ vanish
polynomially. That expectation equals
$\operatorname{tr}(M_{b_0}P M_f P)-\int b_0(Pf)^2$ in multiplication
operator notation. The second term is bounded by $\|f\|_2^2$.

For $b_0=1$, pathwise orthogonality and (3) give the raw conclusion
since $r^{2s}=n/r$. On exceptional samples $\|\widetilde f\|_2^2\le D_n$
by Jensen, so arbitrarily high polynomial probability bounds give
$L^1$ convergence. No conditioning on the selected grid is used.

### 5. Knot recovery and projection

Equation (1) gives the intensity conclusion by the scalar gap argument
in [Section 4 of the oracle proof](sobolev-oracle.md). For any fixed
$0<\gamma<1$ and $f>0$, outside $|Q-a_f|\le\gamma a_f$ the quantity
$f|Q-a_f|$ is bounded by a constant depending on $\gamma,s$ times the
pointwise excess cost. This follows by scaling by $a_f$ when positive
and directly when zero. Integrate, then let $\gamma\downarrow0$.
Exceptional samples contribute negligibly since $Q\le2L$. The count
and weak convergence follow by integrating $Q$ and using its mass
$1/r$ on every cell.

For projection, (3) and the refinement comparison in Step 3 give
both inequalities (11) of the [oracle proof](sobolev-oracle.md) in
expectation. The deterministic scaled costs are at most polynomial
even on exceptional samples. Step 4 with $b_0=\mathbf1_{\{f\le\delta\}}$
gives the localized concentration used in Section 5 of that proof.
All its other inputs are deterministic estimates (7)–(8), the inverse
bound, intensity recovery and uniform integrability of the scaled
raw loss. Thus the same argument gives
$\mathbb E r^{2s}\|(\widetilde f)_-\|_2^2\to0$, including when $D$
is nonzero on a zero set of $f$. Positive-part normalization bounds
the distance to the density set, and projection reduces loss. This
proves the projected assertion. $\square$

The block rule is a general construction for the theorem. The
[recommended histogram](fancy-histogram.md) and the [sliding spline
rule](spline-knots.md) use their own pilot windows and grid rounding.
Their guarantees follow from their respective proofs. The general
construction above has no empirical performance claim.

# Noise response adapted to the bin geometry

[The global statistical comparison](global-risk.md) combines the focus experiment, seven additional meshes and the elementary exterior bounds.

Computer-assisted bounds for [the homogeneous comparison](homogeneous-gap.md).
The probabilistic arguments have not been formalised in Lean.

[Section 8](#8-averaging-on-the-jump-plateaux) gives the strict
comparison with $r_*$ from $2.537$ at every price, by averaging
the noise on each interval where the jump stays constant.
[Section 6](#6-inverting-the-unit-average) gives the $0.83$ bound
from $2.56$ at every price. The [rational checker](../sim/homogeneous/check-bin-response.py)
covers §§1–6. Sections 7 and 8 have separate checks below.
[Section 7](#7-a-lag-shorter-than-every-bin) gives lower bounds
inside the remaining interval by measuring the jumps across cuts.
[Section 9](#9-a-continuous-test-across-the-cuts) improves the interior
bounds by using both measurements together. The
[split test](#using-the-score-of-a-split) then gives $R>0.65363$
from width $1.9$ and $R(1.9,0)>0.65377$.
[Section 5](#5-a-bound-on-the-number-of-bins) bounds the bin count
needed for low risk at any fixed tuning. The [odd derivative test](#a-count-bound-using-three-odd-derivatives)
raises the threshold to $0.3647$ at risk at most $0.8255$.

## Theorem

In the unit-slope Brownian experiment, for any fixed floor $d>0$ and
price $\lambda\ge0$, the limiting lower expected loss per unit length
is at least $0.83$ if any of the following holds:

* $d\ge2.632$,
* $\lambda\ge13.35$,
* $d\le 2\cdot10^{-5}$.

As before the expected fitting gap may be $o(L)$. The
[convex minorant comparison](homogeneous-gap.md#7-a-convex-minorant-bound-and-feasible-cuts)
sharpens the price and small-floor bounds. The strict gap over all
parameters remains open.

Write $g$ for the fitted histogram on $[0,L]$, $P$ for the selected
orthogonal bin projection and $m$ for the count. Let $u_I=\Delta W_I/l_I$
be the noise in the fitted height of a bin of length $l_I$. Then
$B=\sum l_I^3/12$, $N=\sum l_Iu_I^2$, and
$R_L=E\|g-x\|^2/L=E(B+N)/L$. Throughout, $x$ denotes the identity signal.
We use the [Gaussian resampling inequality](noise-response.md) for a
deterministic nonnegative self-adjoint contraction $A$, with $h=AW'$:

$$
 E\langle g-x,h\rangle\ge E\operatorname{tr}(PA)-o(L).
$$

Here one can take any family with $\operatorname{tr}(A^2)=O(L)$.
For each fixed resampling fraction $\epsilon$, the error is bounded by
$\epsilon\operatorname{tr}(A^2)/2+Ee/(2\epsilon)$ with score deficit $e$.
For the infinite-rank convolution below, first take finite Fourier
truncations and pass to the limit for each $L$. Hilbert–Schmidt
convergence gives mean-square convergence of $h$ and the trace pairing
converges since $\|P\|_{HS}^2=m\le L/d$. Then send $L$ to infinity
before $\epsilon$ to zero.

## 1. A triangular kernel and the unused length

Work on the circle of length $L>2d$ for the noise filters only.
Write $b=1_{[-d/2,d/2]}/d$ and use convolution by $b*b$ as $A$.
It is a nonnegative contraction by symmetry of the averaging operator.
The triangular kernel has squared norm $2/(3d)$, so
$E\|h\|^2/L=2/(3d)$. For every selected bin of length $l\ge d$
its diagonal contribution to the trace is at least
$1-d/(3l)$ by integrating the triangle on the bin square.
Wraparound can only increase the answer. Since $l\ge d$ this is
at least $2/3$ per **bin**, but it is the following sum that matters:

$$
 \operatorname{tr}(PA)\ge
 \sum_I \left(1-\frac{d}{3l_I}\right)
 \ge \frac{2m}{3}.
$$

In particular $2\operatorname{tr}(PA)/L\ge 4(1-G)/(3d)$,
where $G=1-md/L$ is the fraction of length left over after assigning
width $d$ to each bin.

At each left endpoint (including zero) centre one copy of the odd ramp
$\psi(y)=-\operatorname{sgn}(y)(d/2-|y|)_+$. The intervals of length
$d$ centred there have disjoint interiors. Write $U$ for their union
and $\phi$ for the sum of the ramps, wrapping the ramp at zero.
It integrates to zero on each bin, and
$2\langle x,\phi\rangle-\|\phi\|^2=Ld^2/4-md^3/6$ by the two end
ramps in each bin. The random choice of the endpoints causes no
independence assumption. With $\check\psi(y)=\psi(-y)$ put

$$
 H=(\check\psi*b)*W'/d .
$$

Then $\langle\phi,h\rangle=\int_U H=-\int_{U^c} H$ by convolution
and the zero integral of the ramp. Indeed the integral over a single
centred interval equals $d(b*H)$ at its centre. These identities hold
simultaneously in the centres by continuity of the convolved fields.
For $|y|\le d$ the absolute value of $\check\psi*b$ is
$\min(|y|,d-|y|)^2/(2d)$, hence $\operatorname{Var}(H(x))=d/160$.

Use $\|x+h-g\|^2\ge2\langle x+h-g,\phi\rangle-\|\phi\|^2$.
Combining with the trace estimate gives

$$
 R_L\ge d^2/12+2/(3d)+
 L^{-1} E\int_{U^c}\left(d^2/6-4/(3d)-2H(x)\right)dx-o(1).
$$

For any floor at least $2.632$ use the fixed ramp and filter width
$d=2.632$ throughout this argument. Let $D=d^2/6-4/(3d)$,
$\sigma^2=d/40$ and $z=D/\sigma$. Charge the negative part on the
whole horizon, even though the gaps are selected from the same data.
The mean charge per unit length is at most
$\sigma[\varphi(z)-z\bar\Phi(z)]\le\sigma\varphi(z)/(1+z^2)$
by the lower Mills inequality. The last expression is less than
$0.000571$, leaving more than $0.83$. The checker compares directly
with the available slack using a positive Taylor sum for the exponential.

## 2. The price bound using capped merges

Assume a subsequence with $R_L\le r+o(1)$, $r=0.83$, and suppose
$\lambda\ge p=13.35$. A bin of length $l$ and noise height $u$ carries
the two nonnegative charges $l(u\pm l/2)^2$. The
[merge identity](gap-analytic.md) bounds the loss of unpenalised score
at a junction by the sum of the facing charges. A merge with loss $J$
has shortfall $(p-J)_+$ paid by the fitting gap. As disjoint merges
can be made simultaneously, summing shortfalls costs at most $2e$
by the two parity classes. Cap each charge separately at $p$.
The two capped charges on a bin sum to at most
$\min(2p,l^3/2+2lu^2)$. Thus

$$
 p(m-1)\le 2e + \sum_I\min(2p,6B_I+2N_I).
$$

This stops a single very long bin from financing an arbitrary number
of adjacent merges elsewhere. The inequality can be used even when
the actual price exceeds $p$.

Fix $a=0.10135$, $C=1-2a$, $t=3.8$, $c=0.688$.
Subtract $a$ times the summed caps from the total loss, adding back
$apm-O(1)-2ae$. On a short bin ($l\le3.77$) the residual is bounded
below by $C N_I+(1-6a)B_I$. On a long bin use $N_I+B_I-2ap$.
Write $C_l=C$ on short bins and $C_l=1$ on long ones.
For any smooth periodic $h$, write $y=x-\mathrm{mid}_I$ on each bin and
$K_I(x)=(x-\inf I)(\sup I-x)/2$. For any scalar $z_l$,

$$
 2\langle g-x,h\rangle_I
 =2\langle u-(1-z_l)y,h\rangle_I-2z_l\langle K_I,h'\rangle_I .
$$

The first term is at most
$C_l(N_I+(1-z_l)^2 B_I)+\|h\|_I^2/C$ by orthogonality.
In the second term subtract $c$ from $z_l K_I$ before applying Young's
inequality with costs $t\|h'\|^2$ and $\sum_I\|z_lK_I-c\|^2_I/t$.
The removed term sums to zero by periodicity. We have
$\int_I K_I=B_I$ and $\int_I K_I^2=l^5/120$.
Optimising the resulting quadratic gives

$$
 z_l=\frac{C_l+c/t}{C_l+l^2/(10t)} .
$$

After rearrangement this proves the pathwise inequality

$$
 B+N\ge 2\langle g-x,h\rangle-\|h\|^2/C-t\|h'\|^2
 -Lc^2/t+\sum_I l F(l)-ap-2ae ,
$$

where

$$
 F(l)=\begin{cases}
 \frac{l^2}{12}\left[\frac{(C+c/t)^2}{C+l^2/(10t)}-4a\right]+ap/l,
    & 0<l\le3.77,\\
 \frac{l^2}{12}\frac{(1+c/t)^2}{1+l^2/(10t)}-ap/l,
    & l>3.77 .
 \end{cases}
$$

Both branches exceed $0.8407$. The second is increasing. The checker
clears the positive denominator in the first and checks all degree-five
Bernstein coefficients on 100 equal subintervals. The Bernstein basis
is nonnegative and sums to one.

Now use the Fourier response argument of [the preceding note](noise-response.md),
with $P_0(y)=1-y/12+y^2/360-y^3/20160$ and multiplier
$P_0(12r\omega^2)/(1/C+t\omega^2)$ on the same band $0<\omega\le5/4$.
Its trace lower bound applies because $EB/L\le r+o(1)$. The resulting
lower bound on the subsequential liminf is

$$
 0.8407-c^2/t+\frac1\pi\int_0^{5/4}
 \frac{P_0(12r\omega^2)^2}{1/C+t\omega^2}\,d\omega>0.83095.
$$

A 2,000-panel right sum suffices. This contradicts the assumed risk.

## 3. Small floors via a scan at two lengths

Use the [earlier small-floor comparison](noise-response.md) with the
improved price cutoff. Suppose $R\le0.83$, so we need consider only
$0\le\lambda\le13.35$. Along a subsequence realising the liminf
the upper bounds on expected centred score per length are
$2.994-0.3405\lambda+o(1)$ up to price 5 and
$2.82-0.3405\lambda+o(1)$ from 5 to 13.35.

Partition into windows of length $D=2.58$, each containing 12,900
blocks of 30 cells of length $h=1/150000$. Use the first $M=12700$
blocks as candidates and leave 200 blocks of clearance.
Within each candidate block scan all 55 contiguous intervals of three
or four cells. Select the largest absolute standardised Brownian
increment across the window. Keep its interval as a bin and use one
bin per intervening gap. As before, omit the first and last windows
and attach bounded terminal gaps. The shortest allowed bin in the
construction has length $3h=2\cdot10^{-5}$.

### The scan

Let $H$ be the expected squared winning increment after standardisation.
For a threshold $z>0$ a single squared increment exceeds it with
probability at least $\sqrt{2z/\pi}\exp(-z/2)/(1+z)$.
For distinct candidates in the same block, the underlying normals have
correlation $\rho$ equal to the overlap count divided by the geometric
mean of the cell counts. The probability that both squares exceed $z$
is at most

$$
 \sum_{r\in\{\rho,-\rho\}}
 \frac{(1+r)^2}{\pi z\sqrt{1-\rho^2}}\exp(-z/(1+r)),
$$

counting both terms also when $\rho=0$. Indeed for each quadrant
bound the bivariate Gaussian density by the exponential of the tangent
to its log at $(\sqrt z,\sqrt z)$ after reflecting coordinates.
Both partial derivatives of log density there are $-\sqrt z/(1+r)$.
Integrating the exponential and pairing opposite quadrants gives the
formula.

Subtract the pair bounds from 55 times the single lower bound to obtain
a Bonferroni lower bound on the block probability. At $z=j/8$ use
$P_j$, the maximum of zero and these bounds over grid indices from $j$
through 440, by monotonicity of the true survival function. Independence
between blocks and a right sum give

$$
 H\ge\frac18\sum_{j=1}^{440}(1-\exp(-M P_j))>23.5362 .
$$

The script rounds square roots and exponentials outwards. The denominator
uses the exact squared correlation. In each summand the factors depending
on signed $r$ in the numerator are increasing in $r$.

### Losses in the gaps

The winning block index is uniform and independent of the winning
interval's offset within that block. Conditional on this index every
losing block has the same expected squared standardised full-block
increment. It is at least $1-84/(M-1)$. Indeed the full-block increments
have expected sum of squares $M$, and the winner's squared standardised
full-block increment is bounded by the largest squared Euclidean norm of
the 30 standardised cell increments in any candidate block. The latter
has mean at most $4\log(M2^{15})<84$ by its exponential moment at $1/4$.
By symmetry the same bound holds given the winner index.

Condition only on the winning block indices in two consecutive windows.
The gap contains a deterministic set of complete losing and clearance
blocks, plus fragments from at most two winning blocks. Its length is
bounded above by the length including both entire winning blocks.
Use this deterministic upper denominator first. All cross terms in
the squared gap increment then have zero conditional expectation by
independent sign flips of entire blocks, which preserve all choices.
Discard the nonnegative fragment squares. The complete blocks account
for at least $198/200$ of the upper length by the clearance. Hence
expected gap noise exceeds $0.98$ per gap.

The expected cross term is zero by sign symmetry. For the bias, bound
the sum of cubes of a selected length and the following gap by the cube
of the distance between successive selected left endpoints. The position
within a window has variance at most $D^2/12$. Indeed with block length
$s=30h$, the index contributes $(M^2-1)s^2/12$ and the independent
offset contributes at most $s^2/4$. The difference between successive
positions is symmetric, so cubing gives a bias per length at most
$D^2/8$ in the limit.

The competing expected score per length is therefore at least

$$
 (23.5+0.98-2\lambda)/D-D^2/8+o(1).
$$

It exceeds both applicable upper bounds at their right endpoints,
hence on both intervals by linearity. This proves the claimed tiny-floor
exclusion.

## Limits of this argument

The price-independent triangular bound alone is weak near $d=1.58$.
Even dropping its negative tail allowance leaves only about $0.63$ there.
The low-price interior still needs a genuinely stronger estimate.

## 4. Keeping the variation within a bin

**Theorem (Computer-assisted).** In the [unit-slope experiment](homogeneous-gap.md),
for every fixed floor $\delta\ge2.61$ and price $\lambda\ge0$, the
limiting lower expected loss per length exceeds $0.83014$. For every
$\delta\ge2.60$ it exceeds $0.8264>r_*$. Both bounds allow an
expected score deficit $o(L)$. An independent AI agent checked
the argument. No human has read this.

The square discarded in §1 contains the variation of the filtered
noise within each bin. We measure it on the first and last unit of
the bin after rescaling. The cuts can seek out places where this
variation is small. To control that choice we average the measurements
over integer translates. The cost of shifting them is an integral over
the parts of the bins left over after allocating one unit per bin.

### Two contrasts

Use $d=2.61$ as the length unit, regardless of the actual floor.
By Brownian scaling the new slope is $t=d^{3/2}$ and every bin has
length at least one. Total loss and price are unchanged. Write $L$
for the rescaled horizon, so the target per length is $0.83d$.
Use the circle and the notation $b,h,U,\phi,H$ of §1 with unit
width. In particular $h=b*b*W'$ and $\phi$ is the sum of odd ramps
centred on the left endpoints. Write $g$ for the fitted histogram
in these units and put
$$
 \beta=0.975,\quad \kappa=5/14,\qquad
 e=g-tx+t\phi-\beta h,\qquad D=t^2/6-4\beta/3.
$$
Apply the response inequality with the filter multiplied by $\beta$.
Keeping the squared residual and the full trace bound in §1 gives
$$
\begin{aligned}
 E\|g-tx\|^2 \ \ge{}&
 L\left(\frac{t^2}{12}+\frac{2\beta(2-\beta)}3\right)
 + E\int_{U^c}(D-2t\beta H(x))\,dx\\
 &+ E\left[\|e\|^2+\sum_I\frac{2\beta\ell_I}{3(1+\ell_I)}\right]-o(L),
 \qquad \ell_I=|I|-1.
\end{aligned}
$$
Here $|U^c|=\sum_I\ell_I$. The trace contribution per bin before
multiplication by $2\beta$ is at least $2/3+\ell_I/(3(1+\ell_I))$.

Set
$$
 Z(x)=\sqrt{12}\int_{-1/2}^{1/2}y\,h(x+y)\,dy,\qquad
 F(a)=\tfrac12[Z(a-1/2)^2+Z(a+1/2)^2].
$$
On the first unit of a bin, take the inner product of $e$ with
$\sqrt{12}\,y$, with $y$ measured from that unit's centre $x$.
The test function has norm one and kills the fitted constant.
Within the bin, $t(x-\phi(x))$ has derivative $t$ on its middle
gap of length $\ell$, zero on the two outer half units. Thus the
inner product equals $-\beta Z(x)-C(\ell)$, where
$$
 C(\ell)=t\sqrt{12}\int_0^r(1/8-v^2/2)\,dv
 =t\frac{\sqrt3}4(r-4r^3/3),\qquad r=\min(\ell,1/2).
$$
The same formula holds on the last unit by reflection. Average the
two squared bounds on $\|e\|_I^2$, even when the two units overlap.
Use $(z+C)^2\ge\kappa z^2-\kappa C^2/(1-\kappa)$. The negative term
is paid for by the extra trace since
$$
 \frac{\kappa}{1-\kappa} C(\ell)^2\le\frac{2\beta\ell}{3(1+\ell)}.
$$
For $0<\ell\le1/2$ the [checker](../sim/homogeneous/check-bin-response.py)
bounds $\ell(1+\ell)(1-4\ell^2/3)^2$ on 1,024 equal subintervals by
taking the two factors at opposite endpoints. Beyond $1/2$ the left
side is constant. After summing we therefore retain at least
$\kappa\beta^2\sum_a F(a)$, with one $a$ per left endpoint.

### Sampling at selected cuts

Take $n=20$ and $-n\le j<n$. Define
$$
 f_j(x)=Z(x+j+1/2)^2,\qquad
 \alpha_j=\frac{\min(n-j,n+j+1)}{n(n+1)},\qquad
 p_j=\sum_{i=-n}^j\big(\tfrac12 1_{\{-1,0\}}(i)-\alpha_i\big).
$$
With $Y=\sum\alpha_j f_j$ and $P=\sum p_j f_j$ we have
$F(x)=Y(x)+P(x)-P(x+1)$ since $p_{n-1}=0$. The key identity is
$$
 \sum_a F(a)=\int_U Y(x)\,dx+\langle\phi,Y'\rangle+
                 \int_{U^c}P'(x+1/2)\,dx .
$$
Indeed, integrate by parts on each of the two half units at $a$
to get $Y(a)$. For consecutive cuts $a,a'$ the last integral
over the intervening gap is $P(a')-P(a+1)$. Sum cyclically.
All these identities hold simultaneously for every set of cuts
by the continuous versions of the fields. In particular $Z$ is
continuously differentiable by the moving integral formula.

Since $\|\phi\|^2\le L/12$, Cauchy–Schwarz bounds the expected
absolute middle term per length by $\sqrt{E Y'(0)^2/12}$. Put
$$
 V(x)=2t\beta H(x)+\kappa\beta^2[Y(x)-P'(x+1/2)].
$$
Charge $(V-D)_+$ on the entire circle, thereby removing all
dependence on which gaps were selected. Stationarity gives
$$
 dR\ge
 \frac{t^2}{12}+\frac{2\beta(2-\beta)}3
 +\kappa\beta^2\left(E Z(0)^2-\sqrt{E Y'(0)^2/12}\right)
 -E(V(0)-D)_+ .
$$
For $L>2n+5$ the joint laws needed at a single point are exactly the
whole-line laws by compact support.

### Rational calculation of the charge

Write $z=Z/\sqrt{12}$. As functions of noise location minus field
centre, the kernels for $H,z,z'$ are respectively
$$
 -\tfrac12\operatorname{sgn}(x)\min(|x|,1-|x|)_+^2,\qquad
 k(x)=\int_{-1/2}^{1/2}y(1-|x-y|)_+\,dy,\qquad -k'(x).
$$
The minus sign differentiates in the centre. Integrating the tent
gives $k$ as a piecewise cubic. All inner products at half-integer
shifts are integrals of polynomials of degree at most six on half-unit
intervals. The checker uses a seven-point rule and verifies its
moments exactly. This gives $EZ(0)^2=43/420$ and
$\sqrt{E Y'(0)^2/12}<0.0284$ by the Gaussian product formula applied
to $Y'=24\sum_j\alpha_j z(\cdot+j+1/2)z'(\cdot+j+1/2)$.

For $s=3.8$ write $s V(0)=\xi^\top B\xi/2+v^\top\xi$ using the
centred Gaussian vector consisting of $H(0)$ and the triples
$(z(j+1/2),z(j+1),z'(j+1))$. The symmetric matrix $B$ has the
diagonal entry $24s\kappa\beta^2\alpha_j$ on the first coordinate of
each triple and entries $-24s\kappa\beta^2p_j$ between the last two.
All remaining entries vanish. Only the first entry $2st\beta$ of $v$
is nonzero.

Let $K$ be the covariance matrix, $A=K^{1/2}BK^{1/2}$ and $w=K^{1/2}v$.
The checker obtains $\operatorname{tr}(A^8)<(3/5)^8$, so all absolute
eigenvalues are below $3/5$. Diagonalising the Gaussian integral gives
$$
 \log E e^{sV(0)}
 =\tfrac12\sum_{j\ge1}\operatorname{tr}(A^j)/j
 +\tfrac12\sum_{j\ge0}w^\top A^j w < 3.60.
$$
Both sums use the exact terms through degree seven. From degree eight
onward use the degree-eight term times $1/(1-3/5)$, valid termwise
in the eigenbasis. No matrix square root is needed since the two
numerators equal $\operatorname{tr}((BK)^j)$ and $v^\top K(BK)^jv$.
Finally $x_+\le e^{sx-1}/s$ gives
$$
 E(V(0)-D)_+\le e^{3.60-sD-1}/s<0.0064.
$$
The checker uses the unrounded upper bound on the log moment and
verifies that the resulting bound divided by $d$ exceeds $0.83014$.

For the second assertion repeat the argument with $d=2.60$ as length
unit. Reducing $t^2=d^3$ reduces the charge proportional to $C(\ell)^2$.
In the log moment the matrix $A$ is unchanged and $w$ scales with $t$.
The exact log moment is therefore nondecreasing in $t^2$, since the
coefficient of $t^2$ from the linear term is
$(w/t)^\top(I-A)^{-1}(w/t)/2\ge0$. Keep the same upper bound $3.60$,
but use the smaller $D=d^3/6-4\beta/3$ in the tail and $d^3/12$ in
the leading term. The checker gives a tail below $0.00726$, leaving
more than $0.8264$ after division by $d$.

## 5. A bound on the number of bins

**Proposition (Computer-assisted).** In the experiment above, for any
fixed floor and price and expected score deficit $o(L)$,
$$
 \liminf_{L\to\infty}\left(R_L+3.3\,Em/L\right)>1.9916 .
 \tag{5}
$$
In particular a subsequence with $R_L\le0.83+o(1)$ must have
$\liminf Em/L>0.352$. An independent AI agent refereed this argument.
No human has read this.

The idea is to keep the mean and the variation of a quadratic on each
bin separate. The variation has a primitive vanishing at both ends.
We can therefore integrate it by parts a second time and choose how
much to charge against each of two derivatives of the noise filter.

### The inequality before averaging

Use a smooth periodic function $h$ and let $t,s>0$ and $c$ be constants.
In a bin of length $l$ write $y=x-\mathrm{mid}_I$ and
$K=l^2/8-y^2/2$. Its mean is $v=l^2/12$. Let $J$ be the primitive
of $K-v$ vanishing at both ends. Then
$$
 l^{-1}\int_I(K-v)^2=l^4/720,\qquad
 l^{-1}\int_I J^2=l^6/30240 .
$$
For any scalar $z$ chosen separately in each bin, bound the residual
$\|x+h-g\|_I^2$ below by testing against $zy$. Since $g$ is constant,
this gives $l(2z-z^2)v+2z\int_I K h'$. In the sum replace $zK$ by
$zK-c$ by periodicity. For $0\le q\le1$ split this integral as
$$
 \int_I [zv-c+(1-q)z(K-v)]h' - qz\int_I J h'' .
$$
Young's inequality for twice this expression costs
$t\|h'\|_I^2+s\|h''\|_I^2$ plus
$$
 l\left[\frac{(zv-c)^2}{t}
 +z^2\left((1-q)^2\frac{l^4}{720t}
             +q^2\frac{l^6}{30240s}\right)\right].
$$
Minimise in $q$ using $\min[(1-q)^2 A+q^2 B]=AB/(A+B)$.
Maximising the remaining lower bound in $z$ by completing the square
gives
$$
 \begin{aligned}
 B+N &\ge 2\langle g-x,h\rangle-\|h\|^2-t\|h'\|^2-s\|h''\|^2
                      +\sum_I l F(l),\\
 F(l)&=\frac{v(1+c/t)^2}{1+v/t+l^4/(60tl^2+2520s)}-\frac{c^2}t.
 \end{aligned}
$$
Here $B$ on the left denotes histogram bias as before.

### A finite check on all lengths

Take $t=1.35$, $s=1.1$, $c=0.66$. As in
[the Fourier response proof](noise-response.md#1-resample-low-frequencies-without-moving-the-truth),
use $h=AW'$ with the same multiplier on each real sine and cosine
pair of frequency $\omega=2\pi j/L$, $j\ge1$. Take the multiplier
$\alpha$ constant on each of 96 successive frequency intervals of width
$1/64$ starting at zero, and zero outside. At midpoint $w$ use
$$
 \alpha=\frac{P((2.8w)^2)}{1+tw^2+sw^4},\qquad
 P(y)=1-y/12+y^2/360-y^3/20160 ,
$$
rounding the quotient down to a multiple of $10^{-20}$.
All weights lie in $[0,1]$. Set
$$
 A_0=\frac1\pi\int(1+t\omega^2+s\omega^4)\alpha^2\,d\omega,\qquad
 T(l)=\frac2\pi\int\alpha P((\omega l)^2)\,d\omega
$$
over the positive frequencies. The three squared norms in expectation
per length sum with their coefficients to $A_0+o(1)$. By the response
inequality, twice the expected pairing is at least twice the expected
trace up to $o(L)$. Each pair contributes to that doubled trace
$4\alpha\sum_I(l/L)\operatorname{sinc}^2(\omega l/2)$. For $l\le7$
replace the squared sinc by its lower polynomial $P((\omega l)^2)$,
valid globally by the cosine Taylor bound. The Riemann sums converge
uniformly for these lengths, since only four coefficients are involved.
Discard the trace on longer bins. This proves (5) once
$$
 F(l)+3.3/l+1_{\{l\le7\}}T(l)-A_0>1.9916
$$
with uniform slack over $l>0$.

The [checker](../sim/homogeneous/check-bin-response.py) integrates
monomials exactly and uses $3.14159<\pi<3.14160$ termwise in the
adverse direction. Multiply the difference by
$l[(1+v/t)(60tl^2+2520s)+l^4]$. On $[0,7]$ all Bernstein coefficients
of the resulting polynomial are positive on each of 70 equal panels.
For the degree-five polynomial $p$ with the trace omitted, check
$x^5p(1/x)$ on 10 equal panels of $[0,1/7]$. The cleared denominators
are bounded on the respective compact intervals after the same change
of variable and scaling. The strict inequalities thus have uniform slack.

### Increasing the derivative cost on long bins

**Proposition (Computer-assisted).** Under the hypotheses of (5),
$$
 \liminf_{L\to\infty}(R_L+3.18\,Em/L)>1.96394 .
$$
Thus $R_L\le0.8255+o(1)$ along a subsequence forces
$\liminf Em/L>0.358$ there. [The checker](../sim/homogeneous/check-bin-response.py)
uses rational bounds. An independent AI agent checked the proof and
arithmetic. No human has read this.

In the proof of (5), replace $t,s,c$ by $0.44,1.42,0.648$ and the width
$2.8$ in the multiplier by $2.9$. Use $u=t$ for lengths $l\le4.24$
and $u=1.55$ for $l>4.24$ in the two applications of Young's inequality
on each bin. The same $c$ on every bin still cancels the integral of
$c h'$. This gives $F_u(l)$, the formula for $F$ above with $u$ in
place of $t$, and charges $u\|h'\|_I^2$. Put $M=0.338$. The extra
charge is at most
$$
 (u-t)M^2 l+(1.55-t)\int_I (h'^2-M^2)_+ .
$$
The second term can be summed over all bins. Thus we can afford the
larger cost on long bins even when those bins depend on the noise.

The limiting variance of $h'$ is
$\sigma^2=\pi^{-1}\int\omega^2\alpha^2\,d\omega$. For $Z$ standard
normal and $z=M/\sigma>2.21$, the limiting charge before multiplication
by $1.55-t$ per length is
$$
 E(\sigma^2 Z^2-M^2)_+
 =2\sigma^2[z\varphi(z)+(1-z^2)\bar\Phi(z)]
 \le 4\sigma^2 z\varphi(z)/(1+z^2)=:C .
$$
The inequality uses the lower Mills bound. The checker bounds $C$
above by evaluating the decreasing factor at $2.21$ and using
$\varphi(0)<0.399$. As in (5), the Bernstein checks give
$$
 F_u(l)-(u-t)M^2+3.18/l+1_{\{l\le7.09\}}T(l)
 -A_0-(1.55-t)C>1.96394
$$
with uniform slack. The three intervals end at $4.24,7.09,\infty$,
with 80, 60 and 12 panels respectively. On the last interval use
the reciprocal coordinate as before.

### A count bound using three odd derivatives

**Proposition (Computer-assisted).** Under the hypotheses of (5),
$$
 \liminf_{L\to\infty}(R_L+2.943\,Em/L)>1.8988121.
$$
In particular a subsequence with $R_L\le0.8255+o(1)$ has
$\liminf Em/L>0.3647$. The [rational check](../sim/homogeneous/check-count.py)
uses only the Python standard library. Two independent AI agents checked
the proof and the arithmetic. No human has read this.

The quadratic $K$ on a bin has a useful symmetry. Its centred part
integrates twice with both boundary terms zero. The resulting
polynomial has the same symmetry, so we can repeat the operation.
This lets us use a filter with small fifth derivative to pay for
variation within the bins.

Put $K_0=K$ on a bin of length $l$, write $v_j$ for the mean of
$K_j$ and $w_j$ for its variance under the uniform law there. For
$j=0,1$ take $K_{j+1}''=K_j-v_j$ with value and derivative zero at
the left end. They also vanish at the right end since both the
integral and the first moment of $K_j-v_j$ vanish. Reflection
therefore shows that $K_{j+1}$ is even about the midpoint, as needed
for the next step. Integration of the polynomials gives
$$
 \begin{aligned}
 (v_0,v_1,v_2)&=(l^2/12,-l^4/720,l^6/30240),\\
 (w_0,w_1,w_2)&=(l^4/720,l^8/1209600,691l^{12}/1307674368000).
 \end{aligned}
$$

Use the first test of §5 with coefficient $z_0$ and allow two
more real numbers $z_1,z_2$ per bin. Set $z_3=0$. Two integrations
by parts at each step give the exact identity
$$
 z_0\int_I K_0 h'=
 \sum_{j=0}^2\int_I
 [z_jv_j+(z_j-z_{j+1})(K_j-v_j)]h^{(2j+1)} .
$$
Subtract $c_j$ from each bracket, with $c=(0.6106,-0.0812,0.01318)$.
This changes nothing after summing over bins by periodicity. By
Young's inequality the analogue of $F$ at derivative costs
$u=(u_0,u_1,u_2)>0$ is
$$
 F_u(l)=\max_{z_0,z_1,z_2}\left\{(2z_0-z_0^2)v_0-
 \sum_{j=0}^2
 \frac{(z_jv_j-c_j)^2+w_j(z_j-z_{j+1})^2}{u_j}\right\}.
$$
The associated charge is $\sum_j u_j\|h^{(2j+1)}\|_I^2$.
The matrix of the subtracted quadratic is positive definite since
all three $v_j$ are nonzero.

Start with $t=(0.379,0.424,0.131)$ and take $u=t$ with $u_0$
increased by the first $k$ increments $a_i$ from this list of
increments and thresholds $(a_i,M_i)$,
$$
 (0.318,0.216),\quad (0.249,0.334),\quad
 (0.181,0.466),\quad (0.728,0.693).
$$
As in the preceding bound, charge $\sum_{i\le k}a_i M_i^2$ per
unit of the bin and $\sum_{i=1}^4 a_i(h'^2-M_i^2)_+$ everywhere.
Thus we can choose $k$ separately at each width.

For the Fourier multiplier put
$$
 D(x)=1+t_0x^2+t_1x^6+t_2x^{10},\qquad
 P_n(y)=2\sum_{j=0}^n\frac{(-y)^j}{(2j+2)!}.
$$
Use the positive part of $P_{11}((3.1x)^2)/D(x)$ at the midpoint
$x$ of each of 128 frequency intervals of width $1/64$ starting
at zero. Round down to a multiple of $10^{-12}$ and use zero
elsewhere. For this multiplier $\alpha$, the checker bounds
$\pi^{-1}\int D\alpha^2$ and $\pi^{-1}\int x^2\alpha^2$ from
above using $3.14159<\pi$. The latter is below $0.1721^2$. Charge
the four excesses in expectation using this larger variance and
the Gaussian formula above. For $z=M_i/0.1721>1$ the upper bound
uses $\varphi(0)<0.398943$ and the Taylor upper polynomial of
degree 62 for $e^{-v}$ at $v=x^2/2$ to bound both $\varphi(z)$ and
$\int_0^z\varphi(x)\,dx$ above. Let $A$ include the norm costs and
the four excesses. Up to $l=16$ use the doubled trace lower bound
$$
 T(l)=\frac2{3.14160}\int\alpha(x)P_{43}((lx)^2)\,dx .
$$
First lower the factor $2/\pi$ on the nonnegative squared sinc,
then apply the cosine Taylor bound. Above 16 use zero.

On the intervals with endpoints
$0,1.02,1.75,2.2,3.36,4.02,4.923,8.195,16,\infty$ take
$k=3,2,1,0,1,2,3,4,4$ respectively. The checker verifies
$$
 F_u(l)+T(l)-A-\sum_{i\le k}a_iM_i^2+2.943/l>1.8988121 .
$$
It multiplies the difference by $l$ times the determinant of the
quadratic matrix and removes a common $l^{14}$. On the last interval
it reverses the coefficients to test in $1/l$. It checks strictly
positive Bernstein coefficients after bisection as needed, including
at the reciprocal endpoint zero. This gives uniform slack, since the
original difference diverges positively at zero and the cleared
denominator after reversal is bounded near infinity. The response
argument and averaging of §5 now give the claim.

## 6. Inverting the unit average

**Theorem (Computer-assisted).** In the [unit-slope experiment](homogeneous-gap.md#the-experiment),
take any fixed price $\lambda\ge0$ and minimum width $\delta$. For
any measurable fit with expected score deficit $o(L)$ and empirical
bin heights, the limiting lower expected loss per length satisfies
$$
 R(\delta,\lambda)>
 \begin{cases}
 0.8302 & \delta\ge2.57,\\
 0.8267 & 2.56\le\delta<2.57 .
 \end{cases}
$$
Both bounds exceed $r_*=3/(2\sqrt[3]6)$. An independent AI agent
refereed the argument. No human has read this.

The idea is to account for the **entire** within-bin variation of a
filtered signal on bins of minimum width. The filter has a frequency
cutoff so that we can undo a moving average even after squaring.
This gives a single function whose integral gives the variation on
*every* unit interval. For longer bins we have to pay for the extra
length. Two Gaussian integrals bound this cost even when the cuts
depend on the data.

### The moving average

As in §4 take $d=2.56$ or $2.57$ as the unit of length for any
$\delta\ge d$. The slope is $t=d^{3/2}$ and $L$ below is the rescaled
horizon. Write $b(x)=\sin(x)/x$ with $b(0)=1$. On the noise circle
use the multiplier
$$
 a(\omega)=0.94-0.64(\omega/\Omega)^4,\qquad
 0<\omega\le\Omega=\rho\pi,\qquad \rho=0.99
$$
on each sine and cosine pair at $\omega=2\pi j/L$, $j\ge1$, and zero
elsewhere. Call the operator $A$ and put $h=AW'$, $f(x)=tx+h(x)$,
extending only $h$ periodically. Write $M$ for averaging over a centred
unit interval and $S$ for averaging the two values at its ends. Put
$$
 Y=Mf,\qquad C=Sf,\qquad Q=M^{-1}(Y^2),\qquad D=SQ,\qquad Z=D-C^2 .
$$
The inverse acts on the finite sum of polynomials times exponentials
in $Y^2$. All frequencies have modulus at most $2\Omega<2\pi$, so
the multiplier $b(\omega/2)$ is nonzero. On polynomials times a
given exponential the operator is triangular in degree, with this
multiplier on its diagonal. Thus the inverse exists, including on
the drift terms. In particular $M^{-1}x^2=x^2-1/12$.

Let $I$ have length $1+g$, $g\ge0$, and let $G=[u,v]$ be the interval
left after removing a half unit at each end. Integrate $Q$ first
over the leftmost unit and then the rest, and average with the
decomposition starting at the right. This gives
$$
 \int_I Q=\tfrac12(Y(u)^2+Y(v)^2)+\int_G D,\qquad
 \int_I f=\tfrac12(Y(u)+Y(v))+\int_G C .
$$
Hence for any constant $z$,
$$
 \int_I(f-z)^2=\int_I(f^2-Q)+\int_G Z+
 \tfrac12\big[(Y(u)-z)^2+(Y(v)-z)^2\big]+\int_G(C-z)^2 .
 \tag{6}
$$
The last two terms together are at least $(Y(v)-Y(u))^2/4$.
When $g=0$ and $z$ is the bin mean of $f$, (6) is exact with
only the first term on the right. It holds simultaneously on all
bins, including bins selected after observing $W$.

### The trace and the extra length

Write $\langle F\rangle=\int_0^\Omega F(\omega)\,d\omega/\pi$ and
use $x=\omega/2$ inside frequency integrals. Define
$$
 T(l)=\langle a\,l b(lx)^2\rangle,\qquad
 H=\langle(2a-a^2)b(x)^2\rangle .
$$
The trace per bin of length $l$ is the Riemann sum $T_L(l)$ for
$T(l)$, with weight $2/L$ per frequency, by integration of the
sine and cosine pair. We use $k=0.8028$, $c=0.62$ and
$$
 2[T(1+g)-T(1)]\ge g(k-cg)_+ . \tag{7}
$$
Indeed $a$ on positive frequencies is the tail mass above
$\omega/\Omega$ (including equality) of
$\nu=0.30\delta_1+2.56u^3\,du$ on $[0,1]$. Integrate over the
initial frequency intervals $[0,\Omega u]$ and change variables
to $l\omega/2$. Then
$$
 T'(l)=\rho\int u b(l\Omega u/2)^2\,d\nu(u)\ge0 .
$$
The [checker](../sim/homogeneous/check-bin-response.py) gives
$2T'(1)>k$. Also $-(b^2)'(x)\le0.55$ for $x\ge0$. Up to $2$,
use $b(x)^2=2\int_0^1(1-u)\cos(2ux)\,du$ and bound the sine in
its derivative from above through degree five. The checker bounds
$2x/3-8x^3/45+2x^5/105$ on 10,000 equal panels. Beyond $2$,
differentiate the quotient and use $1/x^2+2/x^3\le1/2$.
Thus $T''\ge-0.55\rho\Omega(0.30+2.56/6)/2>-c$, proving (7).

We may use (7) for the trace summed over the selected bins up to
$o(L)$. On each fixed compact length interval the Riemann sums
converge uniformly and there are at most $L$ bins. Above a cutoff
$M_0>1+k/c$ use $T_L(l)\ge0$, losing at most $2T(1)L/M_0$ in
the doubled trace. Send $M_0$ to infinity after $L$.

For $g>0$ let $y$ be the average of $Y'$ on $G$. The endpoint
square from (6) pays $g^2 y^2/4$. In combination with (7), the
possible shortfall from $kg$ is bounded by
$$
 g\left(\min(k,cg)-gy^2/4\right)_+
 \le gk(1-y^2/(4c))_+
 \le g V(y)\le\int_G V(Y'),\qquad
 V(y)=\frac{k}{\sqrt c}(2\sqrt c-y)_+ .
$$
The first inequality maximises over the length in parentheses at
$0$ or $k/c$, and the last uses convexity. For $g=0$ there is no
shortfall.

For the fitted histogram $\widehat g$, the response inequality above
applies since $0\le A\le1$ and its rank is $O(L)$. Expand
$\|\widehat g-tx\|^2=\|\widehat g-f\|^2+
2\langle\widehat g-tx,h\rangle-\|h\|^2$.
In expectation $f^2-Q$ contributes $t^2/12+Eh^2-E(Mh)^2$ pointwise,
by the inverse on quadratics and stationarity. The $Eh^2$ cancels.
Use $2T(1)$ per bin, subtracting $2T(1)$ per unit of gap to express
the bound per unit of length. This leaves $Z+k-2T(1)-V(Y')$ on
the gaps. Charge both negative contributions on the whole horizon.
The laws of $Y'$ and $Z$ are stationary. Indeed $Z$ is invariant
under addition of a constant to $f$, so translating the linear
drift has no effect. We obtain
$$
 d R(\delta,\lambda)\ge t^2/12+H-
 \limsup_{L\to\infty}\left\{
 E(2T(1)-k-Z(0))_+ + E V(Y'(0))\right\}. \tag{8}
$$

### Reducing the charge to two normal variables

Let $p(x)=x\cot x$, $p(0)=1$. Both $D$ and $C$ use the multiplier
of $SM^{-1}$, namely $p(\omega/2)$, on $Y^2$ and $Y$ respectively.
For the positive frequencies in the filter write
$x_i=\omega_i/2$, $w_i=\sqrt{2/L}\,a(\omega_i)b(x_i)$. Thus
$$
 Y(s)=ts+\sum_i w_i(\xi_i\sin(\omega_i s)+\eta_i\cos(\omega_i s))
$$
for independent standard normals. At zero,
$$
 Z=t^2/6+2t v^\top\xi+\xi^\top K_o\xi-\eta^\top K_e\eta ,
$$
where
$$
\begin{aligned}
 v_i&=-w_i p'(x_i)/2,\\
 (K_o)_{ij}&=w_iw_j[p(x_i-x_j)-p(x_i+x_j)]/2,\\
 (K_e)_{ij}&=w_iw_j\{p(x_i)p(x_j)-[p(x_i-x_j)+p(x_i+x_j)]/2\}.
\end{aligned}
$$
Indeed the multiplier sends $s^2$ to $s^2+1/6$ and its value on
$s\sin(\omega s)$ at zero is $-p'(\omega/2)/2$ by differentiating
the cosine. The products follow by the addition formulas.

The sign of each quadratic form matters here. For $|x|<\pi$,
the partial fractions of the cotangent give
$$
 p(x)=1-2\sum_{n\ge1}\frac{x^2}{n^2\pi^2-x^2}
 =1-2\int_0^\infty(\cosh(ux)-1)\,d\mu(u),\qquad
 d\mu(u)=\sum_{n\ge1}n\pi e^{-n\pi u}\,du .
$$
The integral identity follows term by term. Put
$s_i(u)=w_i\sinh(ux_i)$, $q_i(u)=w_i(\cosh(ux_i)-1)$ and
$r_i=w_i(1-p(x_i))$. Near zero the density of $\mu$ is $O(u^{-2})$
while $s_i=O(u)$ and $q_i=O(u^2)$. At infinity $2\max x_i\le\Omega<\pi$
ensures integrability of the products. The addition formulas give
$$
 K_o=2\int ss^\top\,d\mu,\quad v=\int u s\,d\mu,\qquad
 K_e=2\int qq^\top\,d\mu+rr^\top .
$$
Since $\int u^2\,d\mu=1/3$ by the quadratic coefficient of $p$,
Cauchy–Schwarz gives $K_o\succeq6vv^\top$. Thus the first three
terms of $Z$ together are at least $6(t/6+v^\top\xi)^2$.

Diagonalise $K_e\succeq0$. Inside the positive part, replace the
weighted sum of independent squared normals by its total weight
times one squared normal, an upper bound in expectation by Jensen
with the normalised eigenvalues. A zero trace needs no replacement.
The odd and even variables are independent. Define
$$
\begin{aligned}
 U&=\langle a^2 b(x)^2p'(x)^2/4\rangle,\\
 J&=\langle a^2 b(x)^2[p(x)^2-(1+p(2x))/2]\rangle,\\
 F&=\langle4a^2\sin^2 x\rangle .
\end{aligned}
$$
These are the limits of $\|v\|^2$, $\operatorname{tr}K_e$ and
$\operatorname{Var}Y'(0)$ by Riemann summation. Consequently the
two charges in (8) are bounded in the limit by
$$
 \begin{aligned}
 C_1&=E\left(2T(1)-k+J X^2-6(t/6-\sqrt U\,Y_0)^2\right)_+,\\
 C_2&=E V(t+\sqrt F\,Y_0),
 \end{aligned}
$$
where $X,Y_0$ are independent standard normals. Passage to these
limits follows by domination by a fixed multiple of $1+X^2+Y_0^2$.

### Certificate

The [rational checker](../sim/homogeneous/check-bin-response.py)
uses outward rounding. With $\omega=\Omega u$ it encloses the
spectral integrals on 16,384 equal panels of $[0,1]$. The factors
$a,b^2$ decrease and $\sin^2 x,-p'(x)$ and the bracket in $J$
increase, the last two by the hyperbolic integral formulas. At panel
ends it evaluates cosine and sinc through degree 28 with the next
term as error bound, using $p=\cos/b$ and duplication for $p(2x)$.
This gives
$$
 H>0.73607,\quad T(1)<0.65377,\quad U<0.04018,\quad
 J<0.17406,\quad F<1.054 .
$$

On $[-6,6]^2$ the integrand of $C_1$ is convex in $X$ and becomes
convex in $Y_0$ upon adding $6U Y_0^2$. Interpolate linearly in
each variable at step $1/32$ and add $6U/(4\cdot32^2)$ for the
quadratic interpolation error. The checker integrates the resulting
linear basis functions against the normal density by the mass and
first moment of each interval. Outside the square, drop the subtracted
square and use the union bound and the normal second tail moment.
For $C_2$ use
$$
 C_2=\frac{k\sqrt F}{\sqrt c}
 [\varphi(z)-z\bar\Phi(z)],\qquad z=(t-2\sqrt c)/\sqrt F ,
$$
rounding $z$ down to a thousandth since the bracket decreases.
The normal integrals use the exponential series in $-x^2/2$ through
terms 179 and 180 to bracket the density and its integral from zero.

| $d$ | Upper bound on $C_1$ | Upper bound on $C_2$ | Lower bound on $(d^3/12+H-C_1-C_2)/d$ |
|---:|---:|---:|---:|
| 2.56 | 0.01520 | 0.00242 | 0.8267 |
| 2.57 | 0.01458 | 0.00225 | 0.8302 |

This proves the theorem via (8). It bounds the loss directly and
leaves the sign of $E(N-m)$ at general tunings open.

### Keeping two Gaussian coordinates in the odd form

**Theorem (Computer-assisted).** Under the hypotheses of §6 the
limiting lower expected loss per length exceeds $0.8256$ for every
floor at least $2.546$, $0.8270$ from $2.55$ and $0.8304$ from $2.56$.
The calculation allows any fixed nonnegative price and an expected
score deficit $o(L)$. An independent AI agent checked the proof
and reproduced the certificate. No human has read this.

Use the reference width $d$ in the first column below. Keep $\rho=0.99$
but raise the multiplier $a$ on its band by $0.03$. In (7) take
$k=0.8273$, $c=0.641$. The derivative calculation uses an atom of
weight $0.33$ at one. Three changes improve (8).

First, by monotonicity of $T$, the bound on $2[T(1+g)-T(1)]$ is at
least $k^2/(4c)$ once $g\ge k/(2c)$. Adding $g^2y^2/4$ gives at least
$gk|y|/(2\sqrt c)$ by AM–GM. For $0<g\le k/(2c)$ the same sum divided
by $g$ is at least $k+g(y^2/4-c)$, hence at least
$k\min(1,|y|/(2\sqrt c))$. Thus in (8) we may use $V/2$.
In the cutoff argument for $T_L$, allow an additional $k^2/(4c)$
per discarded long bin for the improved doubled trace estimate.
The total discarded contribution is still $O(L/M_0)$.

Second, in the finite Gaussian calculation put $e=v/\|v\|$,
$D_o=e^\top K_o e$ and $\sigma=\|(K_o-D_o I)e\|$. Write
$\xi=Y_0e+\xi_\perp$. Keep the cross term and drop only
$\xi_\perp^\top K_o\xi_\perp\ge0$. The resulting lower bound for the odd
quadratic form is $D_oY_0^2+2\sigma Y_0 Z_0$ with $Y_0,Z_0$ independent
standard normals. Here $Z_0$ is the normalised projection onto
$(K_o-D_o I)e$ if $\sigma>0$.

Third, every eigenvalue of $K_e$ is bounded by its Frobenius norm.
With an upper bound $M$ on this norm and an upper bound $J_+$ on its
trace satisfying $M<J_+<2M$, replace the even form by
$M X_1^2+(J_+-M)X_2^2$ inside the expected positive part. Indeed, for
fixed odd coordinates the expectation is convex and symmetric in the
eigenvalues and nondecreasing in each. Pad with zeros, increase the
sum to $J_+$ within the cap, and maximise over the resulting polytope.
At an extreme point at most one weight is strictly between zero and $M$.
The $X_i$ are independent standard normals independent of $Y_0,Z_0$.

Consequently it suffices to bound
$$
 C_1'=E\left(2T(1)-k-t^2/6+M X_1^2+(J_+-M)X_2^2
       -2t\sqrt U Y_0-D_oY_0^2-2\sigma Y_0 Z_0\right)_+,\qquad
 C_2'=C_2/2 .
$$
Use limiting coefficients. The kernels are continuous on the closed
frequency square, so the traces, squared norms and scalar products
converge by Riemann sums. One may take $M,J_+$ arbitrarily slightly
above their limiting bounds and pass to the limit by domination.
Reducing $D_o$ and increasing $\sigma$ can only raise the expectation,
the latter by convexity conditional on $Y_0,X_1,X_2$ and symmetry of $Z_0$.

The [rational checker](../sim/homogeneous/check-wide-projection.py)
uses 32,768 panels for the spectral integrals, obtaining
$H>0.74233$, $T(1)<0.67685$, $F<1.14$, $U<0.04358$ and $J<0.19435$.
For the extra quantities put $dm=a^2 b(x)^2\,d\omega/\pi$,
$h(x)=-p'(x)/2$, and let $K_o(x,y),K_e(x,y)$ be the two kernels
above with $w_iw_j$ removed. Write $A(x)=\int K_o(x,y)h(y)\,dm(y)$.
Then
$$
 D_o=\frac{\int h A\,dm}{U}>0.3019,\qquad
 \sigma^2\le\frac{\int(A-0.3039h)^2\,dm}{U}<0.03934^2,\qquad
 \iint K_e(x,y)^2\,dm(x)\,dm(y)<0.16674^2 .
$$
The middle inequality tests a fixed scalar in place of the least
squares coefficient $D_o$. Both kernels are nonnegative and increasing
in each variable by the hyperbolic integral representations above.
The checker encloses them on a $3072\times3072$ grid by opposite corners.

For $C_1'$ the checker uses unrounded interval bounds and linear
interpolation on $[-6,6]^4$ at step $1/56$. The integrand is separately
convex after adding $D_oY_0^2$, at a cost of at most $D_o/(4\cdot56^2)$.
Outside the cube use twice one plus twice the sum of the four squares
as a bound, then sum over the four tail events. The result is

| $d$ | Upper bound on $C_1'$ | Upper bound on $C_2'$ | Lower bound on $(d^3/12+H-C_1'-C_2')/d$ |
|---:|---:|---:|---:|
| 2.546 | 0.01351 | 0.00200 | 0.8256 |
| 2.55 | 0.01326 | 0.00194 | 0.8270 |
| 2.56 | 0.01267 | 0.00182 | 0.8304 |

### A second square in the odd projection

**Theorem (Computer-assisted).** Under the hypotheses of §6,
$R(\delta,\lambda)>0.8255>r_*$ for every $\delta\ge2.543$ and
$\lambda\ge0$. An independent AI agent checked the proof and
reproduced the certificate. No human has read this.

Use $d=2.543$ with the same filter, $k$ and $c$ as in the preceding
projection bound. We sharpen both charges in (8).

For the first, apply Cauchy–Schwarz to the positive semidefinite
matrix $P=K_o-6vv^\top$ and the vectors $e,\xi_\perp$. We have
$e^\top Pe=D_o-6\|v\|^2$ and $e^\top P\xi_\perp=\sigma Z_0$.
The denominator is positive for all sufficiently large horizons,
as certified below in the limit. This gives
$$
 \xi^\top K_o\xi\ge D_oY_0^2+2\sigma Y_0 Z_0+
 \frac{\sigma^2}{D_o-6\|v\|^2}Z_0^2.
$$
In the limit the last coefficient exceeds $\gamma=0.0317$. Indeed
$$
 \sigma^2=\frac{\int(A-0.3039h)^2\,dm}{U}-(D_o-0.3039)^2
$$
by orthogonal projection. The checker encloses both terms and
$D_o-6U$ by the same panel method as before. Subtract $\gamma Z_0^2$
inside the positive part in $C_1'$. Increasing $\sigma$ still raises
this bound by convexity and symmetry after conditioning also on
$|Z_0|$. Interpolation now costs at most $(D_o+\gamma)/(4\cdot56^2)$
at step $1/56$ after rounding $D_o$ down.

For the second charge replace $V/2$ by
$$
 W(y)=0.20(1.602-y)_++0.32(1.36-y)_++0.09(0.85-y)_+ .
$$
We verify for all $g>0$ that
$$
 2[T(1+g)-T(1)]/g+gy^2/4+W(y)\ge k .
$$
For $g\le0.24$ the last two terms are minimised at $y=1.602$,
since $g\cdot1.602/2\le0.20$. Use (7) and $1.602^2/4\ge c$.
For $g\ge3$ use $W(y)\ge0.8321-0.61y$ and
$2[T(4)-T(1)]>0.61^2$, then complete the square. For the discarded
long bins in the trace argument this costs at most $2T(1)+0.61^2$
per bin since $g(k-W(y))-g^2y^2/4\le0.61^2$.

On each remaining panel $[u,v]$ of length $0.001$ the checker bounds
the first term below by $2[T(1+u)-T(1)]/v$ and minimises
$uy^2/4+W(y)$ at the knots and any stationary points within the
linear pieces. The lower bound for $T(l)$ is
$$
 \rho l\sum_{j=0}^{31}
 \frac{2(-1)^j(l\Omega)^{2j}}{(2j+2)!}
 \left(\frac{0.97}{2j+1}-\frac{0.64}{2j+5}\right),
$$
by integrating the degree 64 upper Taylor bound for cosine in
$b(z/2)^2=2(1-\cos z)/z^2$. Convexity of $W$ gives the same passage
to the whole horizon as in (8). Each hinge expectation uses the
normal tail formula above with its own threshold.

The [checker](../sim/homogeneous/check-wide-projection.py) bounds
the two charges by $0.01204$ and $0.00146$, respectively. Thus (8)
gives
$$
 R > 2.543^2/12+(0.74233-0.01204-0.00146)/2.543>0.8255 .
$$

### How far can this bound go?

**Limitation (Paper).** Even optimising the multiplier and the trace
constants in (8) cannot give a strict comparison for $\delta\le2.48$.
Here we allow any reference width $d\le\delta$ and any bounded,
Riemann integrable multiplier $0\le a\le1$ supported below $\pi$ in
rescaled units, with $k,c>0$ satisfying (7). An independent AI agent
refereed this limitation. No human has read this.

First, when $d\le l_*=\sqrt[3]6$, test the argument on a deterministic
partition into bins of width $l_*$ in original units on horizons that
are integer multiples of $l_*$. Its empirical heights satisfy the
response inequality with equality since $E\langle PW',AW'\rangle=
\operatorname{tr}(PA)$. Every other step through (8) uses only that
bin lengths are at least $d$ and the fitted function is constant on
each bin. This test has loss $r_*$ per length. It bounds the right
side of (8) divided by $d$ even if the intended floor $\delta$ exceeds
$l_*$, because that expression depends only on the reference width
and the filter and trace constants.

For $l_*\le d\le2.48$ even dropping both charges leaves at most
$d^2/12+0.774/d$. Indeed $2a-a^2\le1$ and
$$
 H\le\int_0^1 b(\pi u/2)^2\,du
 \le\sum_{j=0}^4\frac{2(-1)^j\pi^{2j}}{(2j+2)!(2j+1)}<0.774
$$
by the cosine series through degree ten and $3.14159<\pi<3.14160$.
The resulting bound increases on this interval and its value at
$2.48$ is below $0.825<r_*$. Thus reaching the simulated low-risk
region near $1.9$ requires information beyond (8).

## 7. A lag shorter than every bin

**Theorem (Computer-assisted).** In the unit-slope experiment, at
any fixed price $\lambda\ge0$ the limiting lower mean loss per length
exceeds the entry in the second row for any fixed floor $\delta\ge d$.
We allow an expected score deficit $o(L)$ and require empirical bin
heights.

| $d$ | 1.552 | 1.6 | 1.7 | 1.8 | 1.9 | 2 | 2.1 | 2.2 | 2.3 | 2.4 | 2.5 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Risk | 0.581 | 0.589 | 0.606 | 0.626 | 0.647 | 0.669 | 0.693 | 0.719 | 0.747 | 0.776 | 0.808 |

An independent AI agent checked the proof and reproduced all eleven
rows. No human has read this. On an interval shorter than
the floor the fitted height changes at most once. Thus the mean
square of a moving average of the error is determined by its risk
and a single extra number, the sum of squared jumps per length.
We use two estimates for the latter, one from the Gaussian response
on intervals containing a cut and one from the geometry of long bins.
The Gaussian estimate also uses two facts about the fit. Each jump
stays constant across a whole interval of starting points, and the
error has slope $-1$ between cuts.

### Two measurements of the same jumps

Write $g$ for the fitted heights, $e(x)=g(x)-x$, and $R_L=E\|e\|^2/L$.
Continue $e$ periodically and $g(x+L)=g(x)+L$. Include the seam
among the cuts, and let $J_i$ be the jump after bin $i$, so
$\sum_i J_i=L$. Set $M=E\sum_i J_i^2/L$. For lag $u\in[0,d]$
the increment of $g$ is either zero or the unique jump, up to a
null set of starting points. In particular
$$
 L^{-1}E\|g(\cdot+u)-g\|^2=uM,\qquad
 L^{-1}E\|e(\cdot+u)-e\|^2=uM-u^2.
$$
For the centred average $A$ over width $d$ and the forward difference
$D$ at lag $d$, integrating the second identity gives
$$
 L^{-1} E\|Ae\|^2=R_L-dM/6+d^2/12,\qquad
 L^{-1} E\|Dg\|^2=dM.
$$
Here the distance between two uniform points in the averaging interval
has first two moments $d/3,d^2/6$.

Let $\nu$ be the expected length-weighted width law, giving a bin
of width $l$ weight $l/L$ before expectation. Put
$b_l(\omega)=\operatorname{sinc}(\omega l/2)$,
$\langle f\rangle=\pi^{-1}\int_0^\infty f(\omega)\,d\omega$ and
choose
$$
 p=\rho b_d^2+(1-\rho)b_{l_0}^2,\qquad 0<\rho<1,\quad l_0>d .
$$
Take $H$ to be white noise filtered on the circle by $p$, omitting
the constant mode. Set
$$
 \begin{aligned}
 U_l&=\langle b_d^2 p b_l^2\rangle,&
 V_l&=\langle (1-\cos(d\omega))p b_l^2/3\rangle,\\
 U&=\rho U_d+(1-\rho)U_{l_0},&
 V&=\rho V_d+(1-\rho)V_{l_0}.
 \end{aligned}
$$
Then $E\|AH\|^2/L=U+o(1)$, $E\|DH\|^2/L=6V+o(1)$ and the
[response inequality](#theorem) with multipliers $b_d^2p$
and $2(1-\cos(d\omega))p$ respectively gives
$$
 L^{-1}E\langle Ae,AH\rangle\ge\int U_l\,d\nu-o(1),\qquad
 L^{-1}E\langle Dg,DH\rangle\ge6\int V_l\,d\nu-o(1).
$$
Indeed $Dg=De+d$ and $DH$ has mean zero on the circle. Divide
the second multiplier by four before applying the response argument.
The multipliers are square integrable with uniformly bounded sums
of squares per length. The Riemann sums for the trace converge
uniformly over $l\ge d$. On bounded sets of lengths this follows by
continuity on compact frequency intervals and an integrable
$O(\omega^{-2})$ tail. For large $l$ use
$b_l^2\le\min(1,4/(\omega l)^2)$, whose integral and right sum are
$O(1/l)$.

### What the two squares retain

Write $S=DH$, $Z=c+kS$ with $k>0$, and shift the centred average
to write $f(x)=A(e-H)(x+d/2)$. Completing the two squares gives
$$
 \begin{aligned}
 R_L&\ge dM/6-d^2/12+\int(2U_l-U)\,d\nu
       +L^{-1}E\|f\|^2-o(1),\\
 dM/6&\ge d^2/6+\int(2kV_l-k^2V-(d-c)^2/6)\,d\nu
       +(6L)^{-1}E\|Dg-Z\|^2-o(1).
 \end{aligned}
$$
Here $\int Dg=dL$. The last $d$ units of each bin form a plateau
of $Dg$, with value the jump at the right endpoint. The rest of
that bin is a gap of length $w=l-d$ on which $Dg=0$. The following
estimates hold pathwise before we take any expectations. In particular
we need no independence of the cuts from the Gaussian field.

**The average on a gap.** Fix $0<y<d$ and $h>0$. Use the coordinate
$u$ measured from the gap midpoint. We have $f'=-1-S/d$ there, so
for $z\ge0$, integration by parts gives
$$
 \int_{\rm gap} f^2\ge\int_{\rm gap}(-2zuf-z^2u^2)
  =(2z-z^2)w^3/12+\int_{\rm gap} j S,
 \qquad j=\frac zd(w^2/4-u^2).
$$
Use $jS\ge-yj-hj^2/2-(-y-S)_+^2/(2h)$ and pay the last term
over the entire circle. The integrals of $j,j^2$ are $zw^3/(6d)$
and $z^2w^5/(30d^2)$. Maximising the quadratic in $z$ gives
$z=(1-y/d)/(1+hw^2/(5d^2))$. Thus
$$
 \begin{aligned}
 L^{-1}E\|f\|^2 &\ge \int T_l\,d\nu-o(1),\\
 T_l&=\frac{(1-y/d)^2(l-d)^3}{12l(1+h(l-d)^2/(5d^2))}
     -\frac{E(-y-S)_+^2}{2h}.
 \end{aligned}
$$
For signal slope $t_0>0$ replace $1-y/d$ by $t_0-y/d$, taking
$y<dt_0$, since $f'=-t_0-S/d$. In the constants here and below
use the limiting stationary field, with $S$ of variance $6V$.
The Gaussian covariances converge by the same Riemann sum argument
as above.

**The difference on a plateau.** Put $s=d/2$ and fix $B>0$.
Pair each point $x$ of the first half of a plateau with $x+s$.
The sum of the two squared errors in approximating $Z$ by the
same jump is at least $(Z(x)-Z(x+s))^2/2$. Define
$$
 Y(x)=\min\{B,(Z(x)-Z(x+s))^2/4,(Z(x)-Z(x-s))^2/4\}.
$$
The pair pays for both $Y(x)$ and $Y(x+s)$. Taking the minimum
over both directions removes any dependence on the choice of half.
Consequently we can integrate $Y$ on the whole circle at a cost
of $B$ per unit gap length. On the gaps themselves the squared
error is $Z^2$. Charge $r^2$ there for $0<r<c$ and subtract
$(r^2-Z^2)_+$ everywhere. Since the mean gap fraction is
$\int(1-d/l)\,d\nu$, the result is
$$
 \begin{aligned}
 dM/6&\ge d^2/6+\int F_l\,d\nu-o(1),\\
 F_l&=2kV_l-k^2V+
 \tfrac16\left[(r^2-B)(1-d/l)+E Y-E(r^2-Z^2)_+-(d-c)^2\right].
 \end{aligned}
$$

### Jumps next to long bins

For $a\ge d$ and $t>0$ put
$$
 G_l=2a-a^2/l+\frac{(l+d-2a)_+^2}{2l(1+1/(td))}+tl^2/12.
$$
We claim $M+tR_L\ge\int G_l\,d\nu$. To see this, write $l_i$ for
lengths and $w_i$ for the height minus the midpoint. With cyclic
indices,
$$
 J_i=(l_i+l_{i+1})/2+w_{i+1}-w_i.
$$
Test each $J_i^2$ at $a+h_i+h_{i+1}$ using $z^2\ge 2zy-y^2$,
where $h_i=(l_i+d-2a)_+/(2(1+1/(td)))$. Since $0\le h_i\le l_i-d$,
the terms $h_i(l_{i+1}-d)+h_{i+1}(l_i-d)$ pay for $2h_i h_{i+1}$.
Summing leaves
$$
 \sum_i J_i^2\ge 2aL-a^2m+
 2\sum_i [h_i(l_i+d-2a)-h_i^2+(h_{i-1}-h_{i+1})w_i].
$$
Bound the last cross terms below by
$-t\sum_i l_i w_i^2-2\sum_i h_i^2/(td)$ by Young's inequality
and nonnegativity of $h_i$. Substitute the chosen $h_i$ and add
$t\|e\|^2=t\sum_i(l_i w_i^2+l_i^3/12)$ to prove the claim.

### A scalar test on all widths

Combine the lag bound with weight $\beta\in(0,1)$ and the long-bin
bound with weight $1-\beta$. Put $q=(1-\beta)d/6$. The result is
$$
 (1+qt)R_L\ge \int
 [2U_l-U+T_l+d^2/12+\beta F_l+q(G_l-d)]\,d\nu-o(1).
$$
The [rational checker](../sim/homogeneous/check-lag.py) verifies
that the integrand uniformly exceeds $(1+qt)$ times the claimed
risk at every $l\ge d$ for the listed parameters. Here are details
of the check.

Locally in the kernel calculation, with $p=b_j^2$ for $j=d,l_0$,
set $x=\min(l,j)$, $y=\max(l,j)$,
$h=(d+x-y)_+$. The two integrals are
$$
 \begin{aligned}
 U_l&=1/y-x/(3y^2)-(xd^2/6-d^3/30-h^5/(60d^2))/(xy)^2,\\
 V_l&=(xd^2-d^3/3-h^3/6)/(3(xy)^2).
 \end{aligned}
$$
Indeed $B(u)=\langle b_l^2 b_j^2\cos(u\omega)\rangle$ is the
convolution of the triangular densities $(z-|u|)_+/z^2$ for
$z=x,y$. Direct integration gives $B(0)=1/y-x/(3y^2)$ and
$B'(0)=0$ by symmetry. Differentiating the narrower triangle twice
gives $B''(u)=[-2x+2u+(u+x-y)_+]/(xy)^2$ for $0\le u\le d$.
Average $B$ against the width-$d$ triangular density for $U_l$ and
take $(B(0)-B(d))/3$ for $V_l$. Mix the two choices of $j$ linearly.

For $E(r^2-Z^2)_+$ round $k\sqrt{6V}$ down to a multiple of
$10^{-9}$, costing at most $2r\cdot10^{-9}$ by the Lipschitz
constant and the first absolute moment of a standard normal.
Integrate on the interval where the payoff is positive, using the
degree 240 upper Taylor polynomial in $z^2/2$ for $e^{-z^2/2}$
and $1/\sqrt{2\pi}<0.398942281$. For the gap term round
$\sigma=\sqrt{6V}$ up, which increases the expected squared
shortfall. With $x=y/\sigma$ it equals
$$
 (\sigma^2+y^2)\left(\tfrac12-\int_0^x\varphi(t)\,dt\right)
 -y\sigma\varphi(x)
$$
for the standard normal density $\varphi$. Use its lower bound
from the degree 49 Taylor polynomial in $t^2/2$ and
$1/\sqrt{2\pi}>0.3989422$.

To compute $E Y$, let $C(u)$ be the covariance of $Z$ at lag $u$.
Set $P(u)=\langle p^2\cos(u\omega)\rangle$, so
$C(u)=k^2(2P(u)-P(u-d)-P(u+d))$. For each term in $p^2$ use
$$
 \langle b_i^2 b_j^2\cos(u\omega)\rangle
 =\sum_{m,n=-1}^1 e_m e_n\frac{(u+mi+nj)_+^3}{6i^2j^2},
 \qquad (e_{-1},e_0,e_1)=(1,-2,1),
$$
by convolving the two triangular densities, or taking four
derivatives and using vanishing at $-\infty$. The half-sum and
half-difference of the two variables $Z(x)-Z(x\pm s)$ are
independent centred normals by reflection, with respective variances
$$
 a_1^2=(3C(0)+C(2s)-4C(s))/2,\qquad
 a_2^2=(C(0)-C(2s))/2 .
$$
In polar coordinates for two independent standard normals the
squared radius divided by two is exponential of mean one.
Reflect to the first quadrant, split at $\pi/4$ and use the
tangent $t$ of the angle from the nearer axis. Integrating the
capped payoff over the radius gives
$$
 E Y=\frac2\pi\sum_{(i,j)=(1,2),(2,1)}
 \int_0^1 q_{ij}(1-e^{-B/q_{ij}})\frac{dt}{1+t^2},
 \qquad q_{ij}=\frac{(a_i-a_jt)^2}{2(1+t^2)}.
$$
Use zero at $q_{ij}=0$. Since the payoff increases with $q_{ij}$,
take lower bounds on each of 256 equal cells using the endpoints
and enclosing the standard deviations to $10^{-9}$. Use the
reciprocal of the degree 12 Taylor sum for $e^{B/q_{ij}}$ as an
upper bound on $e^{-B/q_{ij}}$, round the contributions down to
multiples of $10^{-9}$ and use $\pi<3.141593$.

Multiply the desired difference by $l^2(1+h(l-d)^2/(5d^2))$.
The result is polynomial of degree at most seven between the
breakpoints $d,2d,2a-d,l_0,l_0-d,l_0+d$ in range. On the final
unbounded interval its degree is at most six. Use the reciprocal
variable there and multiply the polynomial at $1/z$ by $z^6$.
Its value at zero is $qth/(60d^2)>0$. The checker tests positivity
by bisecting until all degree-seven Bernstein coefficients are
positive, computing them by Lagrange interpolation at eight
equidistant nodes. This gives uniform slack on bounded sets,
and the original difference grows quadratically at infinity.

## 8. Averaging on the jump plateaux

**Theorem (Computer-assisted).** Under the hypotheses of §7 the limiting
lower mean risk per length exceeds $0.8256$ at every floor
$\delta\ge 2.537$ and every fixed price $\lambda\ge0$.
An independent AI agent checked the argument and reproduced the
numerical bound. No human has read this.

The difference across a unit interval is constant on a unit interval
around each cut. A test field for that difference therefore costs only
the square of its average on each such plateau. We invert the unit
average as in §6 to compute the cost on the selected plateaux. In the
gaps between plateaux the moving average of the error has a known
slope, which gives a second contribution. We continue the test into
both neighbouring plateaux with zero mean on each.

### A square on the gaps

Use $d=2.537$ as unit of length. Dividing Brownian increments by
$\sqrt d$ restores standard Brownian noise. Heights are multiplied
by $\sqrt d$, the slope becomes $t=d^{3/2}$, and risk per length
is multiplied by $d$. The unnormalised score and price stay unchanged.
Write $L$ for the rescaled horizon, $g$ for the fitted height in these
units,
$e=g-tx$ for its periodically continued error, $M$ for centred unit
averaging and $D$ for the centred difference at lag one. Include the
seam as a cut. The two measurements of §7 give
$$
 L^{-1}E\|e\|^2=t^2/12+
 L^{-1}E\big[\|Me\|^2+\|Dg-t\|^2/6\big].
$$
Use the notation of §7 with reference width one,
$p=0.9 b_1^2+0.1 b_2^2$, $H$ the corresponding filtered noise and
$U_l,V_l,U,V$ as there. For $F=M(e-H)$ the response estimate gives
$$
 L^{-1}E\|Me\|^2\ge\int(2U_l-U)\,d\nu+L^{-1}E\|F\|^2-o(1).
$$
On a gap of length $s=l-1$ we have $F'=-t-DH$. Use the
[gap calculation](#what-the-two-squares-retain) with unit lag,
signal slope $t$, $q=2.533$, $y=t-q$, $h=3.85$ and $a=h/5$.
Since $DH$ has limiting variance $6V$, for a standard normal $Z$
we obtain
$$
 L^{-1} E\|F\|^2\ge\int A_l\,d\nu-K-o(1),\qquad
 A_l=\frac{q^2(l-1)^3}{12l(1+a(l-1)^2)},\quad
 K=\frac{E(q-t-\sqrt{6V}Z)_+^2}{2h}.
$$

### A square on the plateaux

On positive frequencies write $\rho=0.99$, $u=\omega/(\pi\rho)$ and
take the multiplier
$m=0.8184+0.144u^2-0.615u^6$ on $0< u\le1$, zero outside
the band. Extend evenly and omit the constant mode. Let
$Y=c+D m W'$ with $c=4.1036$, where $m$ acts on the circle in the
same way as $p$. Set $x=\omega/2$, $b(x)=\sin(x)/x$,
$P=4\sin^2(x)$ and
$$
 T_l=2\langle P m b_l^2\rangle,\qquad B=\langle P m^2 b(x)^2\rangle .
$$
Since $0.2034\le m\le0.9624$ on the band, $Pm/4$ is a nonnegative
contraction. The response estimate gives
$2E\langle Dg,Y-c\rangle/L\ge\int T_l\,d\nu-o(1)$.
As in §6 let $Q=M^{-1}[(MY)^2]$, which exists since $2\pi\rho<2\pi$.
On each unit plateau $I$ centred at a cut $y$, $Dg$ is constant.
Completing the square against $MY(y)$ gives
$$
 \int_I (Dg)^2\ge2\int_I Dg\,Y-(MY(y))^2=2\int_I Dg\,Y-\int_I Q .
$$
On the gaps $Dg=0$. Use $\int Dg=tL$, $E Q=c^2+B+o(1)$ and charge
$r^2$ per unit of gap with $r=2.042$. Thus
$$
 L^{-1}E\|Dg-t\|^2\ge
 \int [T_l-B-(t-c)^2+r^2(1-1/l)]\,d\nu
 -E(r^2-Q(0))_+-o(1).
$$

To bound the last expectation, let $\mu$ have density
$\pi e^{-\pi s}/(1+e^{-\pi s})^2$ on the real line. Its moment
generating function is $1/b(x)$ for $|x|<\pi$ by the beta integral
and Euler reflection. Write
$$
 MY(v)=c+\sum_i w_i[\xi_i\cos(\omega_i v)+\eta_i\sin(\omega_i v)],
 \qquad w_i=\sqrt{2/L}\sqrt{P_i}\,m_i b(x_i)
$$
for independent standard normals over the positive frequencies of
the band. Multiplication by $1/b(x_i\pm x_j)$ on sum and difference
frequencies gives
$$
 Q(0)=\int \left(c+\sum_i w_i\xi_i\cosh(sx_i)\right)^2d\mu(s)
       -\int\left(\sum_i w_i\eta_i\sinh(sx_i)\right)^2d\mu(s).
$$
Put $x_0=0.4\pi$, $f_x(s)=b(x)\cosh(sx)-1$ and
$$
 R(x)=\frac{\langle f_x,f_{x_0}\rangle_\mu}{\|f_{x_0}\|_\mu},
 \qquad
 \langle f_x,f_y\rangle_\mu=
 \frac{b(x)b(y)}2\left(\frac1{b(x+y)}+\frac1{b(x-y)}\right)-1 .
$$
Each $f_x$ is centred. Project the first square onto the unit vector
$(1-z f_{x_0}/\|f_{x_0}\|_\mu)/\sqrt{1+z^2}$, $z=0.385$.
For the second square replace the quadratic form by its trace times
one squared normal inside the expected positive part, an upper bound
by Jensen as in §6. The two sets of normals are independent. Taking
limits by Riemann sums and Gaussian domination gives
$$
 \begin{aligned}
 J&=\tfrac12\langle Pm^2b(x)^2(1/b(2x)-1)\rangle,\qquad
 S=\langle Pm^2(1-zR(x))^2\rangle/(1+z^2),\\
 \limsup E(r^2-Q(0))_+&\le C
 =E\left[\left(r^2+J X^2-\left(c/\sqrt{1+z^2}+\sqrt S Z\right)^2\right)_+\right]
 \end{aligned}
$$
with independent standard normals $X,Z$.

### Extending the test into a plateau

Put $\eta=0.344$ and $\beta=1.96$.
We strengthen the estimate of $\int F^2$ on gaps of length $s$ by
continuing the test for distance $\eta$ on each adjoining plateau.
The continuations have zero integral, so the unknown jump drops out.

Use $S=DH$ and $A,B$ as local notation in this calculation.
As in [§9](#9-a-continuous-test-across-the-cuts) use
$\int F^2\ge\int[-w F'-(w')^2/4]$. On the gap centred at zero
put $w=A+B(1-4x^2/s^2)$ with $A,B\ge0$ and take both zero for $s=0$.
On each adjoining plateau put
$w=A(1-4v+3v^2)$ at distance $\eta v$ from the gap for $0\le v\le1$,
then zero. The supports of these extensions are disjoint.
On a plateau $F'=J-t-S$ for a constant jump $J$.
The constant term integrates to zero against this extension, which
costs $A^2/\eta$ in derivative energy. Its primitive from the gap
edge vanishes at both ends and has squared integral $A^2\eta^3/105$.
Thus by parts and Young's inequality the remaining integral
of $wS$ is at least
$$
 -\beta A^2/2-\frac{\eta^3}{210\beta}\int_{\rm extension}(S')^2 .
$$
The mean cost per length from the last term is at most
$K'=\eta^3\cdot5.04375/(210\beta)$. Indeed $H$ uses the mixture
of triangular kernels of widths one and two. Its kernel derivative
is odd, taking the values $-0.925,-0.025$ on the first two positive
unit intervals, zero beyond. Its squared norm is $1.7125$ and its
inner product with its unit shift is $-0.809375$. Taking the
difference gives the stated variance. These integrations by parts
are valid since $H$ has a square integrable weak derivative on every
finite circle.

On the gap use $w(t+S)\ge qw-hw^2/2-(q-t-S)_+^2/(2h)$.
After charging $K$ and $K'$ everywhere, the remaining contribution is
$$
 qs(A+2B/3)-(E+hs/2)A^2-2hsAB/3-(4/(3s)+4hs/15)B^2,
 \qquad E=2/\eta+\beta .
$$
Optimising over $B$ and then $A$ gives $lA_l$ plus
$$
 lG_l=\frac{[qs(1+hs^2/30)]^2}
 {4D[ED+hs(1/2+hs^2/60)]},\qquad D=1+hs^2/5,\quad l=1+s .
$$
The optimal $A$ is $qs(1+hs^2/30)/(2[ED+hs(1/2+hs^2/60)])$,
between zero and $q/h$, so the optimising $B$ is nonnegative.

### Checking all lengths

The [rational checker](../sim/homogeneous/check-jump-plateau.py)
verifies that for every $l\ge1$ the following integrand exceeds
$0.8256d$ with uniform slack.
$$
 t^2/12+2U_l-U+A_l+G_l-K-K'+
 [T_l-B-(t-c)^2+r^2(1-1/l)-C]/6 .
$$
It encloses $B,J,S$ on 16,384 equal frequency panels by interval
arithmetic. The two-normal integration of §6 at step $1/64$ applies
to $C$ by putting $2T-k=r^2$, taking $J$ for the coefficient of
$X^2$ and writing the negative square as
$-6(c/\sqrt{6(1+z^2)}+\sqrt{S/6} Z)^2$.
For $K$ it rounds $(t-q)/\sqrt{6V}$ down to a multiple of $10^{-4}$
and integrates the quadratic on the normal tail. For $T_l$ use
$b_l^2=2(1-\cos(l\omega))/(l\omega)^2$ with the upper Taylor bound
of degree 80 on cosine. Integrate the coefficients using the degree
38 cosine series in $P=2-2\cos(\omega)$ with the next term as error.
The sinc evaluations likewise use degree 38 and the next term.
All these latter arguments have absolute value at most $\pi$.

On $[1,6]$ enclose $G_l$ separately on each panel using interval
arithmetic in the displayed formula for $lG_l$ and dividing by $l$.
For the other terms use the estimates at mesh points of step $1/500$.
Bound the interpolation error for these terms by the step
squared times a second derivative bound divided by eight. The
triangular representation gives $|\partial_l^2 b_l^2|\le\omega^2/6$.
Hence $|2U_l''|\le 8/6$ using $\omega^2 b_1^2=P\le4$ and
$\langle p\rangle\le1$, and $|T_l''|\le80/6$ by the frequency cutoff.
For $A_l$ use the product of $s/(1+s)$ and $s^2/(1+as^2)$ times
$q^2/12$. The function $s^2/(1+as^2)$ and its first two derivatives
have absolute bounds $1/a,1/\sqrt a,2$. For $l\ge6$ drop $T_l,G_l\ge0$,
use $U_l\ge1/l-1/l^2$ by §7 and
$A_l\ge q^2(1-1/l-36/(25al^2))/(12a)$.
Thus if $b_*=q^2/(12a)$, the width-dependent terms left in the
tail exceed $b_*+r^2/6$ since
$$
 2-r^2/6-b_*-(2+36b_*/(25a))/6>0 .
$$
The checker verifies the resulting constant lower bound separately.

### What filter tuning can achieve

**Proposition (Paper).** Suppose the scalar bound in §7 or §8 is
required to hold for every bin width at least the reference width
$d$. Even optimising the filters and scalar parameters, the
certified lower bound on risk cannot exceed
$$
 d^2/12+0.8/d\quad\text{in §7},\qquad
 d^2/12+0.765/d\quad\text{in §8}.
$$
In §8 retain the frequency restriction $|\omega|<\pi$ in units of
$d$ for the difference filter. At $d=1.9$ these ceilings are below
$0.722$ and $0.704$, respectively. Both tests therefore need more
information to reach $r_*$ there. These ceilings concern the proof
and give no upper bound on the actual risk. An independent AI agent
checked the argument. No human has read this.

**Proof.** Evaluate the test at width exactly $d$. This is allowed
even if the fitted widths cannot all equal $d$, because the test
is required to work at each width separately. Use $d$ as the unit
of length as in §8, so the deterministic term is $d^3/12$. The
gap contribution is nonpositive. The average term satisfies
$$
 2U_1-U=\langle b_1^2(2p b_1^2-p^2)\rangle
 \le\langle b_1^6\rangle=11/20
$$
by the formula in §7 with both widths one.

For §7 set $m=kp$ in rescaled units and $P=2-2\cos\omega$.
The extra plateau payment $E Y$ is at most the expected square
of the increment of $Z$ over half a unit divided by four.
Consequently the difference term, before the factor $1/6$, is
at most
$$
 \langle P(2m b_1^2-m^2\cos^2(\omega/4))\rangle
 \le\langle P b_1^2 b_{1/2}^2\rangle=3/2.
$$
Indeed $b_1=b_{1/2}\cos(\omega/4)$, so the inequality follows by
completing the square. The convolution of the two triangular
densities of widths $1,1/2$ takes values $5/6,1/12$ at zero and
one, giving the equality. The long-bin term cannot raise this
ceiling. In original units $G_d-d=-(a-d)^2/d+td^2/12$ with $t$
as in §7. Its contribution of at most $qtd^2/12$ to the numerator
is covered by the extra factor $qt$ on the deterministic term
on the left. This proves the first bound since $11/20+(3/2)/6=0.8$.

In §8 discard the nonpositive charges. Completing the square in
the difference multiplier gives
$$
 T_1-B\le\frac1\pi\int_0^\pi P b_1^2\,d\omega
 =\frac1\pi\int_0^\pi
 \frac{6-8\cos\omega+2\cos(2\omega)}{\omega^2}\,d\omega<1.29 .
$$
For the last inequality extend the nonnegative integral to
$u=3.141593$. Bound the first cosine below by its degree 14
Taylor polynomial and the second above by its degree 16 polynomial.
This gives the rational upper bound
$$
 \frac1{3.141592}\sum_{j=1}^{8}
 \frac{(-1)^j(2\cdot4^j-8\,1_{\{j<8\}})u^{2j-1}}{(2j-1)(2j)!}
 <1.28954.
$$
Now $11/20+1.29/6=0.765$. Divide by $d$ to return to risk per
original unit of length.

## 9. A continuous test across the cuts

**Theorem (Computer-assisted).** Under the hypotheses of §7, for
$\delta\ge d$ the limiting lower risk per length exceeds the entry
in the second row, at every price.

| $d$ | 1.539 | 1.6 | 1.7 | 1.8 | 1.9 | 2 | 2.1 | 2.2 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| Risk | 0.587 | 0.596 | 0.613 | 0.631 | 0.6509 | 0.672 | 0.695 | 0.7198 |

An independent AI agent checked the cubic test and its arithmetic.
No human has read this.

Section 7 tests the moving average on the gaps. At either end of a
gap the average continues into a plateau, where its derivative
contains the same jump as the second square in §7. This lets us
extend the test across both plateaux. On a long gap the
average must change substantially or the noise must pay for the
change. Extending the test captures some of this cost even on short gaps.

### A single charge for gaps and plateaux

Use §8's units and centred operators, with slope $t=d^{3/2}$.
Use a finite mixture $p$ of §7's triangular filters at widths $j\ge1$.
Write $U_l,V_l$ for the resulting weighted averages of §7's kernels,
and $U,V$ for their averages at the filter widths with the same
weights. The response inequalities follow by linearity. Every
multiplier is still a nonnegative contraction after the same
normalisation.
Set $S=DH$, $F=M(e-H)$, $Z=c+kS$ and $J=Dg$. Thus $F'=J-t-S$.
By §7 the expected risk in these units is at least
$$
 \int [t^2/12+2U_l-U+2kV_l-k^2V-(t-c)^2/6]\,d\nu
 +L^{-1}E\int [F^2+(J-Z)^2/6]\,dx-o(1).
$$
Here $c>t$, $0<k\le1$. For any nonnegative continuous piecewise
smooth periodic function $w$ the integral of $F^2$ is at least
$\int(-w F'-(w')^2/4)$ by completing a square and integrating
by parts. We may choose $w$ after observing the fit.

Take $0<r<c$, $0<y<t$, $y'\ge0$ and $h>0$, $0<h'\le18$. Put
$$
 C(S)=\max\left\{\frac{r^2-Z^2}6+\frac{(-S-y)_+^2}{2h},
                    \frac{(-(1-k)S-y')_+^2}{2h'}\right\}.
$$
On a gap $J=0$. On a plateau minimise over all real $J$.
In the two cases respectively this gives
$$
 -w F'+(J-Z)^2/6+C(S)\ \ge\
 \begin{cases}
 r^2/6+(t-y)w-hw^2/2,&\text{gap},\\
 (t-c-y')w-(3+h')w^2/2,&\text{plateau}.
 \end{cases}
$$
Indeed the minimum over $J$ is $w(t-c+(1-k)S)-3w^2/2$ before
adding $C$. Both lines use $aw+hw^2/2\ge-(-a)_+^2/(2h)$ for $w\ge0$.
The mean charge on the whole circle tends to $E C(\sqrt{6V}\,G)$
for a standard normal $G$, by §7 and quadratic growth.

### Choosing the continuous function

In a bin of length $l=1+s$ the gap has length $s$ with half a
plateau on each side. On the gap use $w=A+B(1-4x^2/s^2)$ in
coordinates centred there. On a plateau between gaps with boundary values $A_-,A_+$, in
coordinates $0\le x\le1$ measured from its left end, take
$$
 w(x)=A_-(1-x)^3+A_+ x^3.
$$
This gives a continuous, nonnegative test on the circle, including
when a gap has zero length. Each boundary value contributes one
quarter of its magnitude to the plateau integral. The charge
$\int[(w')^2/4+(3+h')w^2/2]$ there is
$$
 \left(\frac9{20}+\frac{3+h'}{14}\right)(A_-^2+A_+^2)
 +\left(\frac{3+h'}{140}-\frac3{20}\right)A_-A_+ .
$$
Indeed $\int_0^1x^2(1-x)^2\,dx=1/30$ and the cubic product
integrates to $1/140$. For $h'\le18$ the mixed term is
nonpositive and can be discarded in an upper bound on the
charge. Thus each gap can use the entire adjacent plateau on
each side without paying twice for their overlap.

Use $A,B\ge0$, both zero when $s=0$. Integrating the previous
inequalities less $(w')^2/4$ gives a lower bound of $r^2s/6$ plus
$$
 gA+jB-D_0 A^2-2C_0 AB-(E_0/s)B^2,
$$
where
$$
 \begin{aligned}
 g&=(t-y)s+(t-c-y')/2,& j&=2(t-y)s/3,\\
 D_0&=hs/2+9/10+(3+h')/7,& E_0&=4hs^2/15+4/3,& C_0&=hs/3 .
 \end{aligned}
$$
The parabola costs $4B^2/(3s)$ in derivative energy. Write $H_s$ for the maximum,
with $H_0=0$. The maximisers for $s>0$ are
$$
 A=\frac{(E_0 g-s C_0 j)_+}{2(D_0 E_0-s C_0^2)},\qquad
 B=\frac{s(j-2C_0 A)}{2E_0}.
$$
The determinant is positive by expansion. Since $g\le 2D_0(t-y)/h$
and $j=2C_0(t-y)/h$, we have $A\le(t-y)/h$ so $B\ge0$.
This proves the lower bound after averaging the following expression
against $\nu$ and dividing by $d$,
$$
 t^2/12+2U_l-U+2kV_l-k^2V-(t-c)^2/6
 -E C(\sqrt{6V}\,G)+(r^2s/6+H_s)/l .
$$

### Rational checks and limitation

Run [check-lag.py](../sim/homogeneous/check-lag.py) with Python 3.
The rows for this test specify $d$, the target risk, $m,\rho,k,c,r,y,h,y',h'$.
Use widths $1,m$ with weights $\rho,1-\rho$ unless the row
specifies an extra component $(j,\gamma)$, in which case move
weight $\gamma$ from $m$ to $j$.
For the mean charge put $\sigma=\sqrt{6V}<1$. Only arguments
$S=-\sigma z$, $z\ge0$ contribute. Adding $z^2/6$ to the charge
makes it convex, so linear interpolation on $[0,6]$ at step $1/64$
costs at most $1/(24\cdot64^2)$. At the nodes enclose $\sigma$ to
$10^{-10}$. Integrate the nonnegative linear basis functions using
the degree 99 and 100 Taylor sums for $e^{-v}$ at $v=z^2/2$,
integrating in $z$ for the zeroth moment and using the exponential
itself for the first. The checker rounds the primitive bounds outwards
at $10^{-18}$. On $z>6$ the charge is at most $10z^2$ since
$h,h'\ge0.1$ and $r<4$. Thus the omitted integral is at most
$10(6+1/6)\varphi(6)<10^{-6}$ by Mills' bound.

In the width test keep $t^2=d^3$ in the first term and round $t$
down at $10^{-10}$ elsewhere, which only decreases the lower bound.
Let $W$ be $l^2$ times the last display less $l^2 d$ times the
target, omitting $H_s$ and using the upper charge. For every $s\ge0$
the checker proves either
$$
 4E_0 W+lsj^2>0
$$
by taking $A=0$, or both
$$
 E_0g-sC_0j\ge0,\qquad
 4(D_0E_0-sC_0^2)W+l(E_0g^2-2sC_0gj+sD_0j^2)>0
$$
using the displayed maximisers. Indeed §7 gives polynomials of degree
at most five for $l^2 U_l,l^2 V_l$. Take all positive breakpoints
$s=j-2,j-1,j$ for each filter width $j$, accounting for the
positive part and the interchange of $l$ and $j$ in §7.
The three tests therefore have degree at most eight on each piece.
Use Bernstein coefficients with bisection through $s=128$. Beyond
that point the last two degrees are at most three and five. For each
polynomial of degree at most $n$ substitute $s=128+z/(1-z)$ and
multiply by $(1-z)^n$, computing the endpoint at one by the $n$th
forward difference divided by $n!$. Strict positivity there also
gives uniform slack since the cleared denominator in the last risk
test has degree five.

**Limitation (Paper).** At $s=0$ the gain $H_s$ vanishes. Even
dropping the charge and the square in $t-c$, completing squares in
the two filters as in §8 bounds this test above by
$d^2/12+(11/20+1/6)/d$, since $U_1=11/20$ and $V_1=1/6$ for the
pure unit filter. At $d=1.9$ this is below $0.6781$. Further progress
towards $r_*$ there needs a constraint beyond this scalar test.
Two independent AI agents checked this observation. No human has read this.

### Using both halves of a jump plateau

Use separate triangular filters for the average and the jump. The two
response inequalities in §7 allow this choice. Compute $U_l,U$ with
the average filter $H_F$ and $V_l,V$ with the jump filter $H_J$.
The widths are $1,m,j$ for both, with respective weights
$(p_2,1-p_2-q_2,q_2)$ and $(p,1-p-q,q)$. Write
$$
 W=DH_F,\qquad X=DH_J,\qquad Z=c+kX,\qquad F'=J-t-W .
$$
Take $0<\theta<1$, $1\le n<2$, $a=\theta k^2/(24n)$,
$v=6V$ and $b,z>0$. Replace the common charge by
$$
 C(W,X)=\max\left\{\frac{r^2-Z^2}6+\frac{(-W-y)_+^2}{2h}
       +ab1_{X\ge-z\sqrt v},\quad
       \frac{(kX-W-y')_+^2}{2h'}\right\}.
$$
On a gap this leaves the indicator term to spare. On a plateau the
minimum over $J$ before adding the charge is
$w(t-c+W-kX)-3w^2/2$ and the discarded term is $(J-Z-3w)^2/6$.

**Using the same jump twice.** For $0\le x\le1/2$ put
$\Delta f=f(x)-f(x+1/2)$ in plateau coordinates.
Two squares against a common $J$ pay at least half the squared
difference. Since $(u+v)^2\ge\theta u^2-\theta v^2/(1-\theta)$,
the integral of the omitted square over the plateau pays at least
$$
 \int_0^{1/2}\left[\frac{\theta k^2}{12}(\Delta X)^2
             -\frac{3\theta}{4(1-\theta)}(\Delta w)^2\right]dx .
$$
The two cubics in $\Delta w$ have opposite signs and the square
of each integrates to $153/1280$. Thus increase $D_0$ by
$3\theta(153/1280)/(2(1-\theta))$ to pay for both neighbours.
The maximisers above still apply since $D_0$ only increases.

**Sharing the contribution.** The cuts depend on the noise, so use
a contribution valid for either partner. Set $L_\pm=X(x)-nX(x\pm1/2)$
and $T=nz/(2-n)$. Credit each point of the circle
$$
 a\left[1_{X\ge-z\sqrt v}\min\{b,L_+^2,L_-^2\}
       -(n-1)^2X^2 1_{X>-T\sqrt v}\right].
$$
On gaps the added charge pays this amount. For a plateau pair $X,X'$
use
$$
 (X-nX')^2+(X'-nX)^2-(n-1)^2(X^2+X'^2)=2n(X-X')^2 .
$$
If $X\le-T\sqrt v$ and $X'\ge-z\sqrt v$ then
$X-nX'\le(n-1)X$, so omitting the deduction there is valid.
If both miss the threshold both contributions are nonpositive.
Thus the positive term of the integral pays both contributions.
Subtract the mean credit from $E C$. Gaussian convergence suffices
since all discontinuity thresholds have probability zero and
fourth moments are bounded.

**Mean credit.** In the limiting stationary law write
$Y=(L_++L_-)/2$, $Z'=(L_+-L_-)/2$, $A=\operatorname{Var}Y$,
$B=\operatorname{Var}Z'$ and $D=\operatorname{Cov}(Y,X)>0$.
Use the half-step covariances of §7. By symmetry $Z'$ is independent
of $(X,Y)$. The uncapped minimum is $(|Y|-|Z'|)^2$, of mean
$A+B-4\sqrt{AB}/\pi$. On $X<-z\sqrt v$ its contribution is
$$
 (A+B)\bar\Phi(z)+q_0^2z\varphi(z)-2\sqrt{2B/\pi}\,M,
 \qquad q_0=D/\sqrt v,
$$
where, for $\sigma^2=A-q_0^2>0$,
$$
 M=E[|Y|1_{X<-z\sqrt v}]
 =q_0\varphi(z)(2\Phi(q_0z/\sigma)-1)
  +\sqrt{2A/\pi}\,\bar\Phi(z\sqrt A/\sigma).
$$
Indeed conditional on $X=-u\sqrt v$, the mean absolute value is
$2\sigma\varphi(q_0u/\sigma)+q_0u(2\Phi(q_0u/\sigma)-1)$.
Integrate against $\varphi(u)$ for $u>z$ using integration by parts
on $u\varphi(u)$. The second moment follows by conditioning likewise.

Capping at $b=w_0^2\max(A,B)$ costs at most
$2(A+B)[w_0\varphi(w_0)+(1-w_0^2)\bar\Phi(w_0)]$ by
bounding the minimum by $\max(Y^2,(Z')^2)$. Subtract both costs and
$(n-1)^2v[1-T\varphi(T)-\bar\Phi(T)]$ from the uncapped mean,
then multiply by $a$. Use the normal primitive bounds above and
round square roots outwards at $10^{-10}$.

**Mean charge.** Write $X=\sqrt v\,u$, $W=\gamma u+\eta s$ with
independent standard normals $u,s$. Take
$\gamma=\operatorname{Cov}(W,X)/\sqrt v$,
$\eta=\sqrt{\operatorname{Var}W-\gamma^2}$. Compute the covariances
from six times the second kernel of §7 averaged with the corresponding
pair of filters. On $[-6,6]^2$ split the $u$ interval at $-z$ and
include both one-sided limits. For fixed $s$ the charge plus $u^2/6$
is convex on each piece. For fixed $u$ the charge is convex in $s$.
Thus successive linear interpolation on meshes $1/128$ and $1/6$ is
an upper bound after adding $1/(24\cdot128^2)$. Use the normal
primitive enclosures above for the integrals of the linear basis
functions. Round these nonnegative integrals up to multiples of
$10^{-9}$. Round the three coefficients down to the same mesh,
allowing errors of $12\cdot10^{-9}$ in $W,kX$ at the nodes.
Outside the square the charge is at most $21(u^2+s^2)$ since
$\operatorname{Var}W,v<1$, $ab<1$ and $h,h'\ge0.1$.
A union bound and Mills' inequality give a tail at most
$84(6+2/6)\varphi(6)<4\cdot10^{-6}$.

The [checker](../sim/homogeneous/check-lag.py) uses $p$ in place
of $\rho$ in the rows above. The arguments named weights, extra
and pair specify $(p_2,q_2)$, $(j,q)$ and $(\theta,z,w_0,n)$.
All width polynomials and their degrees stay as above.

### Using the score of a split

**Proposition (Computer-assisted).** Under the hypotheses of §7,
$$
 \begin{aligned}
 R(\delta,\lambda)&>0.58871 &&(\delta\ge1.532,\ \lambda\ge0),\\
 R(\delta,\lambda)&>0.65363 &&(\delta\ge1.9,\ \lambda\ge0),\\
 R(1.9,0)&>0.65377 .
 \end{aligned}
$$
A second AI agent checked the argument and the arithmetic.
No human has read this.

Long bins are unlikely because an empirical fit could split them
unless the Brownian increments nearly cancel the signal contrast.
This lets us spend less of the bound on those lengths.
By the [local law](knot-noise.md#the-original-fit-with-data-chosen-width-and-price)
it suffices to treat exact optima.

For all three bounds use the [paired contribution](#using-both-halves-of-a-jump-plateau)
with the two filters. For the last inequality take $d=1.9$. At zero price
and floor $1.9$ a bin longer than two in these units admits a
strictly improving split almost surely. Otherwise the cumulative
data would be affine on an open interval. The
[checker](../sim/homogeneous/check-lag.py) verifies the scalar
test on $0\le s\le1$.

For the first two inequalities it suffices to consider $d\le\delta<D$
and $0\le\lambda<p$ in the corresponding row below. For $\delta\ge D$
use the ordinary §9 bounds at $1.6$ and $2$ respectively. For
$\lambda\ge p$ use the [price bounds](homogeneous-gap.md#a-lower-bound-inside-the-unresolved-region)
at $0.25$ and $0.8$ respectively. These use only the ordinary
tests at $1.7$ and $2.2$.

| $d$ | $D$ | $p$ | $H$ | $a_0$ | $r_0$ | $z_0$ | $b_0$ |
|--:|--:|--:|--:|--:|--:|--:|--:|
| 1.532 | 1.6 | 0.25 | 4.25 | 0.008 | 0.58873 | 3.418 | 1.373 |
| 1.9 | 2 | 0.801 | 3.625 | 0.01 | 0.653655 | 3.39 | 1.75 |

The checker verifies that the scalar lower bound of §9 divided
by $d$ exceeds $r_0-a_0(l-H)_+$. Add $a_0d(s+1-H)_+$ to the constant term before multiplying
by $l^2$, and include $s=H-1$ as a breakpoint. The last
polynomial on the infinite ray now has degree six.

Fix $h\ge H$ and take the middle fraction $\alpha=0.12$ of each
bin of length $l\ge h$. Each point $x$ there splits it at distances
$a,b$ from its ends with $a+b=l$ and $a,b\ge q=(1-\alpha)h/2>D/d$.
Thus the split is feasible. The squared difference of the two
empirical heights times $ab/l$ is the unpriced gain, at most
$\lambda<p$. Since $ab/l\ge(1-\alpha^2)h/4$,
$$
 \frac{W(x)-W(x-a)}{a}+\frac{W(x)-W(x+b)}{b}
 \ge th/2-2\sqrt{p/((1-\alpha^2)h)}.
$$
At a fixed $x$ the suprema of these two terms over distances at
least $q$ are independent absolute standard normals divided by
$\sqrt q$, by Brownian time inversion and reflection after extending
$W$ to the line. Take a union bound over four signs and integrate in
$x$. The expected length fraction of all bins of length at least $h$
is at most
$$
 \frac4\alpha\bar\Phi(z(h)),\qquad
 z(h)=\tfrac14\sqrt{1-\alpha}\,(dh)^{3/2}-\sqrt{p/(1+\alpha)} .
$$
The checker verifies $z(H)>z_0$ and $z'(H)>b_0$. Integrate
this tail bound over $h\ge H$ to bound the mean deduction.
By convexity of $z$ and Mills' inequality this costs at most
$$
 \frac{4a_0\varphi(z_0)}{\alpha b_0 z_0^2}.
$$
Indeed $\varphi(z(h))\le\varphi(z_0)e^{-z_0 b_0(h-H)}$.
Using the reciprocal of the degree 40 exponential sum at
$z_0^2/2$ gives costs below $0.000020$ and $0.000022$
respectively. Subtracting from $r_0$ proves both claims.

# Noise response adapted to the bin geometry

[The global statistical comparison](global-risk.md) combines the focus experiment, seven additional meshes and the elementary exterior bounds.

Paper proof draft for [the homogeneous comparison](homogeneous-gap.md).
The [rational checker](../sim/homogeneous/check-bin-response.py) verifies
the constants. The probabilistic arguments have not been formalised in Lean.

## Theorem

In the unit-slope Brownian experiment, for any fixed floor $d>0$ and
price $\lambda\ge0$, the limiting lower expected loss per unit length
is at least $0.83$ if any of the following holds:

* $d\ge2.632$,
* $\lambda\ge13.35$,
* $d\le 2\cdot10^{-5}$.

As before the expected fitting gap may be $o(L)$. The zero-price
exclusion $d\le0.54$ from [noise response](noise-response.md) still
applies. The strict gap over all parameters remains open.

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

The remaining region for positive price lies inside
$(2\cdot10^{-5},2.632)\times(0,13.35)$ in floor and price coordinates.
The price-independent triangular bound alone is weak near $d=1.58$.
Even dropping its negative tail allowance leaves only about $0.63$ there.
The low-price interior still needs a genuinely stronger estimate.

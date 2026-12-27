### Both costs at zero price

**Proposition (Paper).** At zero price, for $0<a\le\delta\le b$,
the exact selected partition satisfies
$$
 \limsup_{L\to\infty}\frac1L E[-2X-2B]
 \le \tfrac43 E M_{1/2}-D(a)-2a\,U(b).
$$
Here $D$ uses the spacing of contacts of the convex minorant, and
$U$ uses the positive height of the selected cuts above that minorant.
Only $U$ requires a bound on the largest bin. No human has read this.

Use (6) with any lower survival coefficient $j$ from §8 or below.
For $n=0,1,2$ let $p_{h,n}$ be its right side with **both** arguments
of $j$ decreased by $nh$. Write $p_0(z)$ for the same right side
with the initial factor $h$ removed, then $h$ set to zero. Take
$$
 \begin{aligned}
 D(a)&=\tfrac12\sum_{n=0}^2\int_0^a z(a-z)p_{h,n}(z)\,dz,\\
 U(b)&=\int_{2b}^\infty p_0(z)
   \int_0^\infty \exp\left(-r^2/u-
     \left[z-u+4\sqrt{2/\pi}\sqrt{(z-u)/(zu)}\right]r\right)\,dr\,dz,
 \qquad u=z/2-b .
 \end{aligned}
$$
One may use any fixed $h>0$ in $D$. The limit $h\downarrow0$ used
for $U$ is independent of this choice.

Indeed twice the integrated height of the interpolant above $S$ equals
$$
 \int K\,d\nu+\sum_{[l,r]\in\pi}(r-l)
 \big[(H-S)(l)+(H-S)(r)\big].
$$
We estimate the two terms separately.

**Reusing flat stretches of the contact map.** For $n=0,1,2$
and each $s$ with
$$
 0\le T_{s-nh}=T_s<T_{s+h}=T_{s+(n+1)h}\le L
$$
charge $\tfrac12 z(a-z)_+$ to the two outer contacts, where
$z=T_{s+h}-T_s$. By the pair inequality in §8 this is covered by
half of $K$ at each outer contact. Integrate in $s$ and sum over
$n$. Each slope $t=s-nh$ is used at most once on the left, since
$n$ specifies the first strict increase along $T_t,T_{t+h},\ldots$.
The same argument backwards applies on the right. Thus all charges
are paid by $\int K\,d\nu$.

The law of $T_h-T_0$ restricted to $T_{-nh}=T_0<T_h=T_{(n+1)h}$
dominates the density $p_{h,n}$ on positive displacements. Repeat
the two-cell argument for (6). Require the two extra support lines
at slopes $-nh,(n+1)h$ to touch in the left and right cell respectively.
The left extra line lies below the original left line to the right
of the left cell. At the outer end its height above the old line
is at most $nh\epsilon$. Thus it suffices on the exterior to reduce
the initial clearance to $(l'-nh\epsilon)_+$ and the initial
outward drift to $-a_0-nh$, where $a_0$ is the inner end of the
left cell. Use the reflected change on the right. The clearance
reduction disappears after division by $\sqrt\epsilon$, so Fatou
gives precisely the two shifted factors. When integrating the test
function over cell locations, require both minimisers on each side
to belong to their common cell. For unequal minimisers the shrinking
cell eventually misses at least one. For equal minimisers the
normalised integral has the same limit as for (6). Translation
and integration over $s$ now give the lower bound $D(a)$ per length.

**A cut on a long interval between contacts.** At zero price every
bin has width at most $2\delta$ almost surely by
[free splitting](noise-response.md#which-bins-can-attain-the-floor).
For $y-x>2b$ let $m_b(x,y)$ be the positive part of the minimum
of $H$ minus its chord on $[x,y]$, taken over the central closed
interval of length $2b$. Set $m_b=0$ otherwise. When
$0\le x=T_s<T_{s+h}=y\le L$ with $y-x>2b$, the central interval
contains an interior cut. Its height above $S$ is at least $m_b$,
since $S$ lies below the chord. Every cut $t$ is strictly between
$T_s$ and $T_{s+h}$ for a set of $s$ of length at most $h$, by
monotonicity. Each interior cut has weight at least $2a$ in the
endpoint sum. Consequently the expected endpoint sum divided by
$L$ is at least
$$
 \frac{2a}{h}\,E[(1-(T_h-T_0)/L)_+ m_b(T_0,T_h)] .
$$
Here we used translation invariance of the recentered path. Let $L$
grow and then let $h$ decrease to zero.

To lower bound $E m_b(T_0,T_h)$, take a layer $r>0$ and use the
same two cells as in (6), of inner separation $z>2b$. Fix
$0<u'<u=z/2-b$ and let $q$ on $[0,z]$ rise linearly from zero to
one in time $u'$, stay at one and fall linearly to zero on the last
$u'$. In the middle bridge calculation require the clearance over
the higher support line to exceed $r q$ throughout the open middle
interval. The central interval for the actual two contacts then
lies on the plateau for sufficiently small $\epsilon$. The actual
chord between the contacts exceeds the higher line by at most
$h(z+2\epsilon)$, since the two supporting slopes differ by $h$.
This event therefore gives $m_b\ge r-h(z+2\epsilon)$ if we integrate
layers directly. Equivalently, for the event $m_b>r$ apply the
calculation with lift $R=r+h(z+2\epsilon)$ in place of $r$.

In the transition density proof of (6) substitute $B+R q$ for
the clearance path, with $B$ the positive bridge from $l$ to $r_0$
(where $r_0$ denotes the right clearance). The endpoints are fixed.
The extra log factor from the undrifted bridge density is
$$
 -R[B(u')+B(z-u')-l-r_0]/u'-R^2/u'.
$$
This follows by translating just the two intermediate ordinates
in their Gaussian transition densities, since the shift interpolates
linearly between them. The drift exponent in §8 adds
$-R(z-u')+hR q(w)\ge -R(z-u')$. Apply the same joint Jensen bound,
now also using the limiting positive-bridge mean
$2\sqrt{2/\pi}\sqrt{u'(z-u')/z}$ at both intermediate times.
For precision in the limiting argument one may take
$u'=(1-\eta)(z/2-b)$ for fixed $0<\eta<1$. Test against continuous
nonnegative functions supported on compact subsets of $z>2b$,
including the indicator $1_{\{m_b>r\}}$ on the actual contact pair
in the cell integral. The same bounded convergence and Fatou steps
as in §8 apply. Let $\eta\downarrow0$. We obtain the density lower
bound $p_{h,0}(z)$ times the exponential in $U$, with $r+hz$ in
place of $r$. Integrate over $r>0$, divide by $h$ and apply Fatou
as $h\downarrow0$. For the $j$ used below, which chooses among
different polynomials, use continuity almost everywhere and Fatou
also in the inner integral. This proves the endpoint bound.

### A survival estimate from several tangents

**Lemma (Paper).** Here is a sharper lower survival coefficient for
the preceding proposition. Write $\tau=1/4$. Replace $t^2/2$ in
the exterior survival calculation by the maximum of its tangents at
$0,\tau,\ldots,k\tau$ for an integer $k\ge2$. With initial drift
$v$, write $x_i>0$ for the heights at $(i+1/2)\tau$, $0\le i<k$.
When $v+k\tau>0$, the following integral over these $k$ positive
variables is a valid lower coefficient:
$$
 \begin{aligned}
 &\frac{32}{\sqrt\pi}\left(\frac2\pi\right)^{(k-1)/2}
 \exp\left[-\frac18\left(v^2/2+\sum_{i=1}^{k-1}(v+i\tau)^2\right)\right]\\
 &\quad{}\times\int
 x_0\exp\left(-\sum_{i=0}^{k-1}(q_i x_i^2+\tau x_i)\right)
 \left(\prod_{i=1}^{k-1} 2\sinh(4x_{i-1}x_i)\right)
 2\sinh((v+k\tau)x_{k-1})\,dx,
 \end{aligned}
$$
where $q_0=6$, $q_{k-1}=2$ and all other $q_i=4$.
No human has read this.

Indeed, on the first interval of length $1/8$ the killed density
divided by the initial height tends to
$16x_0\varphi_{1/8}(x_0-v/8)$. On each subsequent interval of
length $\tau$ the density from $x$ to $y$ at drift $w$ is
$\varphi_\tau(y-x-w\tau)(1-e^{-2xy/\tau})$ by reflection. Finally
multiply by $1-e^{-2(v+k\tau)x_{k-1}}$ to survive forever. Fatou
and collecting factors give the formula. We can also take the
larger of this lower bound and $2v_+$ by using the initial tangent
alone.

### Numerical details of the two costs

**Computer-assisted.** The [checker](../sim/homogeneous/check-area.py)
takes $h=3/4$ and clips $k$ to $[2,16]$ after rounding $7-3v$ to
the nearest integer. Keep odd powers through degree 119 in each
$2\sinh$ and integrate out one variable at a time. The resulting
one-dimensional moments have integrands $x^{2m}e^{-q x^2-x/4}$.
Replace $e^{-x/4}$ by its degree 15 Taylor minorant and round
negative lower bounds up to zero. For the remaining Gaussian
integrals $I_j=\int_0^\infty x^j e^{-qx^2}\,dx$ use
$I_0=\sqrt{\pi/q}/2$, $I_1=1/(2q)$ and
$I_{j+2}=(j+1)I_j/(2q)$. Only even moments enter with a positive
sign, so rounding $I_0$ down works throughout.

Use full cells of side $1/128$ in $z$ and in $0\le x\le3$,
doubling for symmetry. For $U$ stop at $z=5$. At each survival
factor use the smaller argument on the cell by monotonicity of
the true survival probability. Bound the area exponent as for (6).
The inner $r$ integral equals $\sqrt{u/2}\,\bar\Phi(q)/\varphi(q)$
at $q=(z-u)\sqrt{u/2}+4\sqrt{(1-u/z)/\pi}$. Use the upper argument
by monotonicity and the lower Mills bound from §8. Arithmetic
rounds down at scale $10^{18}$ or finer for positive factors.
For $e^{-x}$ take $(1-x/2^{24})^{2^{24}}$ by repeated squaring
with downward rounding and positive base. The bounds
$3.14159265<\pi<3.14159266$ suffice.

For example $D(a)+2aU(b)>0.0412$ throughout $1.09\le\delta\le1.30$
by subdivision, with the stronger bound $0.0433$ from $1.13$ in
this range. The checker uses each subinterval's lower endpoint
$a$ and upper endpoint $b$.

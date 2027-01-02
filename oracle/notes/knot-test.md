# A one-sided statistical test for positive knot noise

[The two-triangle test](knot-triangle.md) extends this argument to a region using a fresh validation stream.

We study the unrestricted Brownian fit at floor $1.58$ and price $0.24$,
with unit slope. The object is
$K_*=\liminf_{L\to\infty} E(N-m)/L$ in original length units.
The test below has a finite-sample guarantee under the independent
uniform bit model. The sign of this deterministic constant is still
an open mathematical question.

## Comparison and test

Use [the two-state comparison](knot-tilt.md), at $h=1/64$, $K=14$,
$t=1.58^{3/2}$, $q=0.225$, $z=0.3$. Increase $T$ to **512**.
The sliding argument works for every $T>2K$ with the corresponding
factor $\beta_l=T/(T-l+h)$. The long-edge and rounding allowances do
not depend on $T$. Use the coupled upper extrema from that comparison.

Let $A$ be the full maximum over continuous cuts on this block, per
length in floor coordinates, using the common grid trapezoid in place
of the common area integral. This preserves its expectation. Let $U$
be the two-state sliding upper program and set
$$
 H=A+z-U-th^2/12-10^{-7}.
$$
Then $K_*\ge t^{1/3} E H/q$. The full maximum is convenient for the
proof. Only one feasible fit is needed to bound it from below on a draw.

**Test theorem.** Suppose independent blocks supply values $v$ with
$v-0.0005\le H$. A failed draw stops the experiment without rejection.
For any **fixed** $a\ge0$, under $K_*\le t^{1/3}a/q$,
$$
 P\left(\sup_{n\ge1}\prod_{r=1}^n
 \frac{(5.5+v_r-0.0005)_+}{5.50001+a}\ge 1/\alpha\right)
 \le\alpha .
$$
Indeed $E(-5.5-H)_+\le10^{-5}$ by the bound below. Each nonnegative
factor therefore has conditional mean at most one, taking zero on
failure. Apply the maximal inequality for nonnegative supermartingales.
There is no Gaussian approximation to the sampling distribution.
At a fixed sample size the same conclusion follows by Markov's inequality.
At a preselected confidence level one can invert the test in $a$ because
the rejection sets are nested. The guarantee allows stopping on success.
Changing the tilt after looking at the validation paths would need a
separate correction.

## Controlling rare negative scores

Compare the selected upper path to the **same lattice sites** in the
lower fit, using grid ordinates instead of extrema. Write
$D_i=\max(w_i-v_i,M_i^*-w_i)$ for the larger cell excursion,
$D=\max_i D_i$. Each of the two excursions has the absolute normal
law with variance parameter $h$. Different cells are independent for
these level-free variables. On a grid edge put
$$
 Z=\mathrm{area}_{ij}-l(w_i+w_j),\quad
 Y=Z-tl^3/12,\quad N_{ij}=(w_j-w_i)^2/l .
$$
Here area means twice the trapezoidal integral. On a fixed edge $Z$
is centred normal with variance $(l^3-lh^2)/3$, independent of
$N_{ij}\sim\chi^2_1$, by orthogonality of the grid increment coefficients.
Fixed disjoint edges use independent increments.

For the interior edges the cost of replacing the upper noise by the
grid noise is bounded by completing the square. With
$\gamma=\beta_l(1-q)/t$, grid increment $u$, and change $d$,
$$
 [\gamma(u+d)^2-u^2/t]/l
 \le \gamma d^2/[(1-t\gamma)l]\le2.01d^2 .
$$
In fact $\beta_l<1.029$. The sum of $d^2$ is at most four times the
sum of the visited $D_i^2$. The cross term changes by at most
$2(1.029)lD$. The extra factor on $Y$ costs at most $0.029Y_+$.
Dropping the nonpositive tilted price costs at most $0.122$ per
length versus the original price. The shift after subtracting $z$
costs at most $0.009$ per length, counting all edges.

If a gap at either block end is strictly between zero and one, discard
the adjacent upper edge for this comparison. The uncovered lengths
are now zero or in $[1,15]$. Fill each nonempty gap of length $s$
by $\lfloor s\rfloor$ grid bins, as equal as possible, with lengths
between one and two. Define
$$
 P=\max_{\rm paths}\sum D_i^2/T,\quad
 Q=\max_{\rm paths}\sum Y_+/T,\quad
 R=\max_{ij}(Z-0.095l^3+0.79N_{ij})_+,\quad
 C=\max_{\rm fills}(-\sum Z)_+ .
$$
Here $C$ maximises over a **single** end at a time, and $P$ sums
over vertices. Each discarded edge before the factor and shift
costs at most $R+28D+3.2D^2$, using
$(u+d)^2\le2u^2+2d^2$. Each fill has negative score bounded above
by $C+15(t/3+0.122)$. Consequently
$$
 -H\le8.04P+2.058D+0.029Q+0.122+0.009+0.00005
 +\frac{2}{512}\big[1.029(R+28D+3.2D^2)+C+15(t/3+0.122)\big].
$$

Use thresholds $(P,D,Q,R,C)=(0.26,0.9,6.5,64,32)$.
The right side there is less than $4.9$. For clarity, the following
tail bounds give ample room to integrate the excesses.

* There are at most $513(e\,32769/513)^{513}<e^{5.2T}$ paths by
  counting vertex subsets. At exponent 28 the moment of $D_i^2$
  is bounded by $2\sqrt8$. At exponent 0.95 the moment of $Y_+$
  is at most two since $0.95/6<t/12$. Hence
  $P(P>x)\le\exp(T(6.95-28x))$ and
  $P(Q>x)\le\exp(T(5.9-0.95x))$.
* $P(D>x)\le65538e^{-32x^2}$. In particular the expected excesses
  over 0.9 and 0.81 for $D$ and $D^2$ are at most
  $65538e^{-32(0.81)}$ divided by $64(0.9)$ and 32 respectively.
* There are fewer than $3\cdot10^7$ edges. At exponent $0.55$ the
  exponential moment for the expression inside $R$ before taking
  positive part is below three since $0.55/6<0.095$ and
  $(1-2(0.55)(0.79))^{-1/2}<3$. Thus
  $P(R>x)\le9\cdot10^7 e^{-0.55x}$.
* There are fewer than 2000 fills, with variance of the summed
  cross terms at most $4(15)/3=20$. Thus $P(C>x)\le2000e^{-x^2/40}$.

Integrating each from its threshold and multiplying by its coefficient
gives a sum below $10^{-5}$. This argument does not assume that edges
chosen by the program have Gaussian increments.

## Numerical error budget

This is a hand audit, conditional on ordinary round-to-nearest binary64
with correctly rounded basic operations and square root. The build in
[knot-test.sh](../sim/homogeneous/knot-test.sh) disables contraction
and does not enable fast math. We used GCC 14.2 on x86-64. The following
bounds apply to a successful run of [the sampler](../sim/homogeneous/knot-draw.h)
and [the dynamic programs](../sim/homogeneous/knot-test.cpp).

Couple a word to the leading bits of an ideal uniform, measuring from
the nearer endpoint. For the upper half, complementing the leading
word and taking a fresh uniform remainder has exactly the required
conditional law. If the retained integer is below $2^{54}$, the sampler
reads an extra word. With the $2^{28}$ abort threshold the distance
has relative error below $5\cdot10^{-16}$, including omitted bits.
A cell uses a uniform angle on $[0,\pi/2]$ and two independent
Rayleigh radii scaled by $\sqrt h$. Its time fraction is the sine
squared. The drop $b$ and rebound $c$ are the radii times sine and
cosine respectively. This is the Brownian minimum decomposition
(arcsine time and the independent Rayleigh endpoints of the two
meanders). The upper surrogate uses $-\log(1-e^{-2bc/h})$.

Here are conservative intermediate error bounds. Put $u=2^{-53}$.
Products of at most $m$ rounding factors have error at most
$mu/(1-mu)$. For sums of signed series apply this bound termwise
and multiply by the ratio of the absolute series to the result.

* The sine series ends at degree 23 on $[0,\pi/2]$. The first
  omitted term divided by the result is below $10^{-19}$, and the
  absolute series ratio is below three. There are fewer than 60
  rounding factors per term including additions. The relative input
  condition number is at most one. For twice the inverse hyperbolic
  tangent the argument is at most $1/3$ up to rounding. The positive
  series through degree 35 has relative tail at most
  $x^{36}/(37(1-x^2))$ and fewer than 60 factors per term.
  For $-\log x$ the power-of-two reduction to $[1/2,1]$ is exact.
  For $-\log(1-x)$ with small $x$ the argument $x/(2-x)$ avoids
  cancellation. Together these give relative errors below $2\cdot10^{-13}$
  in $b,c$ (each below 1) and absolute error below $10^{-12}$ in
  the time fraction. At times up to 512 the stored times are within
  $10^{-12}$ in absolute units. The length guard accepts only feasible
  edges, including exact grid-grid comparisons.
* For the surrogate, $x=2bc/h$ has relative error below
  $5\cdot10^{-13}$. The series for $1-e^{-x/1024}$ through degree 13
  has relative tail below $10^{-19}$, absolute series ratio below
  two and fewer than 50 rounding factors per term. The ten doublings
  $s\mapsto s(2-s)$ have relative condition number at most one on
  $[0,1]$, contributing below $4u$ per step (a rounding overshoot
  of one is harmless by the quadratic identity $1-(1-s)^2$).
  The resulting relative error is below $10^{-12}$. Taking the
  negative log gives absolute error below $3\cdot10^{-12}$, using
  the same reduction with at most 120 powers of two, since each
  endpoint distance is at least $2^{-36}$. By the Euclidean norm
  inequality for the two components $b-c$ and the square root of
  the log term times $2h$, the error in the square root used for
  the high state is below $4\cdot10^{-7}$.
* The level guard and at most 65538 additions give errors below
  $2\cdot10^{-8}$ in grid and low ordinates, hence below
  $2.5\cdot10^{-7}$ in either state. Each stored area has error
  below $3\cdot10^{-5}$, using $2T(2\cdot10^{-8})$ for input error
  and $32769u(2T)(129)$ for accumulation, with room for local sums.
* For an upper edge, changing both ordinates by at most
  $2.5\cdot10^{-7}$ changes the weighted square by at most
  $0.402(513)(5\cdot10^{-7})$. The endpoint linear part costs at
  most $1.029(14)(5\cdot10^{-7})$ and the area difference at most
  $1.029(6\cdot10^{-5})$. The lower edges use ordinate errors below
  $2\cdot10^{-8}$ and length errors below $3\cdot10^{-12}$,
  with absolute length derivative below 35000 on these edges.
  The remaining arithmetic costs below $10^{-6}$ per edge in
  either program. Indeed edge terms have absolute sum below
  $4\cdot10^5$ even before area cancellation, with fewer than
  100 operations and denominators bounded away from zero. Finite
  path accumulators stay below $3\cdot10^8$ in magnitude, with
  at most four additions involving a previous total per transition.
  The unreachable sentinel cannot win against a feasible path.

Taking maxima does not amplify a uniform score error. Each path has
at most $T$ edges and the result is divided by $T$. These bounds,
including the final lower area, normalisation, allowances and decimal
printing, give the claimed one-sided budget of $0.0005$. The lower
search restricts the predecessor list, which only weakens the lower
estimate. The upper search enumerates every allowed predecessor
and both states.

## Validation result

We ran 2048 fresh blocks at this single tilt with no retries. The
[reported raw scores](../sim/homogeneous/knot-validation.txt) average
0.01653439491. Multiplying by $\sqrt{1.58}/0.225$ gives a point estimate
0.09237 (ordinary SE 0.00126) for the feasible comparison before the
roundoff allowance. This is a lower-bound calculation, not a direct
estimate of $K_*$.

At $a=0$ the final product is above 385.57. At $a=0.00362$ it is
above 100.20. Inverting at 99% gives the one-sided confidence bounds
$$
 K_*\ge 0.02022,\qquad
 \liminf_{L\to\infty} E(B_{\rm orig}+N)/L\ge 0.84570.
$$
The second follows on the same event from the deterministic binwise
inequality $B_{\rm orig}+m\ge 3L/(2\sqrt[3]6)$. No claim of simultaneous
coverage over tuning parameters is made.

Run `python3 knot-e.py knot-validation.txt` from the
[simulation directory](../sim/homogeneous/) to recompute the products
with downward decimal rounding. Run `bash knot-test.sh > fresh.txt` for
a new experiment. The driver reads the operating system's pseudorandom
stream from `/dev/urandom`. Independence and uniformity are modelling
assumptions. Only per-block scores were saved, so the archived run
supports recomputing the test statistic but cannot replay its input
bits. The error analysis is a paper argument and has not been checked
in Lean or by an interval arithmetic engine.

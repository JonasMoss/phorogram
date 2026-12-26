# Upper sums for the two-generation calculation

Read [the argument](../../../notes/cart-two.md) first. These are deterministic integrals for continuous cuts. The executable does not simulate paths. This is a computer-assisted proof draft, with hand bounds for quadrature and floating-point evaluation, not interval software or a Lean certificate.

Run in this directory with Python 3, mpmath and GCC. Keep assertions enabled. The two runs need different columns. Use the **stump** column from the first and **child** from the second. The coarser root sum printed by the second is a diagnostic.

```sh
python small.py
python gauss.py > /workspace/gauss-check.h
cmp gauss.h /workspace/gauss-check.h
g++ -std=c++17 -Wall -Wextra -O3 -fopenmp -fno-math-errno -ffp-contract=off -fno-trapping-math -march=native -mprefer-vector-width=512 bound.cpp -o /workspace/cart-bound
/workspace/cart-bound 256 256 0 8
/workspace/cart-bound 64 128 16 8
```

## The small maximum

In the integral in section 3 of the note, truncate both half-integrals and the center integral at 5. Outside, one of three bridge coordinates is at most $-5$, at cost at most $3e^{-12.5}$ by the Gaussian tail bound (variance at most 1). On each square use the smallest absolute normal arguments and the largest endpoint gaps for the survival factor. `small.py` rounds upwards with integer arithmetic in units of $10^{-15}$, using $\phi(0)\in[0.398,0.399]$ and lower and upper exponential bounds by repeated squaring. The upper sum including tails is 0.007466287343457.

## Parameter boxes

Use symmetry, $p=1/4+t^2/4$, $0<t<1$, $q=1-p$. The factor in (1) including both orientations and the Jacobian is
$$t\,\phi(m-A)/(2\sqrt{pq}).$$
Split $t$ and $m$ uniformly into $N$ and $M$ cells. On each box the two entrance bounds below are constant apart from a possible $1/t$. For the remaining weights use $8\times8$ subboxes. On one subbox $A$ is increasing in $p$, so use the upper $A$ in $H$ and in $\lambda$, the minimum distance between the $m$ and $A$ intervals for $|z|$, the lower $pq$ in the denominator, and the upper left or right length in $b_i$. The tube uses the largest radius in the **coarse** box. The grids here are dyadic, including the height endpoints $1/2,15/4$. All parameter cell endpoints are exact in binary64.

### Uniform walls for a side of fraction $P\in[l,h]$

Usually stop enforcing the parent at $U=4l-1$, put $\rho=1$ and use the original time. If $h<1/3$, put $U=4h-1$, $\rho=(4l-1)/U$ and use old time $\eta u$ with $\eta=(4P-1)/U\in[\rho,1]$. Divide Brownian motion and the boundaries by $\sqrt\eta$. Hence the original entrance coefficient is at most the computed one times $1/\sqrt\eta=\sqrt U/t$. In this case the factor $t$ in the outer integral cancels. Only the short side can require this rescaling. In the other boxes replace $t$ by its upper endpoint.

In both cases use the upper envelope
$$g_*(u)=m_{\max}\frac{u}{\sqrt{1-h+u}+\sqrt{1-h}}
             -k_*u/(1+u),\qquad k_*=c l^{3/2}\sqrt\rho.$$
Indeed the rescaled positive term is increasing in $\eta$, and $\sqrt\eta/(1+\eta u)\ge\sqrt\rho/(1+u)$. The tube can be enforced on any subinterval of $[1/(3\rho),3]$. The upper side is bounded above by $r_{\max}\sqrt u-k_*u/(1+u)$ and the lower side below by $-r_{\max}\sqrt u-c h^{3/2}u/(\sqrt\rho(1+u))$. The code skips the tube for $\rho\le0.13$. Some segments deliberately keep just one of the two upper constraints. A segment with no constraints has the free heat kernel.

Replace the boundaries by lines on each time step $[x,y]$.

* Above the parent use its chord plus
$$\left(\frac{m_{\max}}{8(1-h+x)^{3/2}}-\frac{k_*}{(1+y)^3}\right)_+
 (y-x)^2/4.$$
This follows by bounding $-g_*''/2$. For $x=0$ keep zero at the left end and use four times the correction at the right end, by $u(y-u)\le uy$.
* Above the tube use a tangent to the square root at the midpoint and the chord for the negative drift. Below it use the tangent to the whole convex function at the midpoint. Either upper line is valid where both apply. Their values need not match across knots.

## Integration at the time knots

Use the entrance density in the note on step one. For any subsequent duration $d$, from $x$ to $y$, use the density $\phi_d(y-x)$ times one factor
$$1-\exp(-2ab/d)$$
per active wall, where $a,b$ are the nonnegative gaps to that wall at the two ends. This is exact for one linear wall by bridge reflection. The product is an upper bound for two walls. Conditional on the endpoints, staying below and staying above are oppositely monotone events of a bridge with nonnegative covariance. One can see association on any finite grid from the independent-increment representation $B(v)=(1-v)W(v/(1-v))$ and pass to a dense grid. Given knot values, different pieces are independent. Intersect both neighboring endpoint restrictions at each knot.

### Truncation and quadrature allowance

Write $d_1$ for the first duration. Scale the entrance density by $\sqrt{d_1}$ for this error analysis. Relative to free Brownian motion its weight is at most $2(1.601+|N|)$ with $N$ the standardized first increment. Discarding values beyond seven standard deviations at any knot costs less than $10^{-7}$ in these units. On $|N|\le10$ use $24\cdot24\cdot 2e^{-49/2}$ and on its complement integrate the normal first moment. The implementation truncates slightly farther out.

Each real integration interval is divided into panels of length at most $3.501$ times the smaller adjacent step standard deviation. Use 22-point Gauss–Legendre. Here are details of a uniform error estimate, including the two-wall case.

1. Hold the neighboring values fixed and analytically continue the incident kernels in the integrated knot. For each incident kernel work in its own step standard deviations and multiply the density by the step standard deviation. In the Bernstein ellipse of parameter $3.5$ around a panel the real excursion outside the panel is bounded by $R<1.564$ and the imaginary semiaxis by $T<2.814$. The standardized wall rise has magnitude $L\le1.601$ by the assertions. For real overshoot $e$ beyond a wall, the gap at the other endpoint is bounded by the absolute real increment plus $L$. At most one wall can have negative gap. Combine its exponential with the Gaussian by completing the square. For imaginary part $v$ this bounds the absolute kernel by
$$4\phi(0)\exp\{v^2/2+2e^2+2eL\}.$$
For no violation set $e=0$. The exponent is less than 10. Indeed along the ellipse, with $u$ the absolute cosine of the angle and $a$ the panel half-width, take $e\le a((3.5+1/3.5)u/2-1)_+$ and $v^2=a^2((3.5-1/3.5)/2)^2(1-u^2)$. On the part with positive overshoot the bound is convex in $u$, so use the two endpoints. The first kernel with its linear entrance factor is also bounded by 36000, since its real endpoint before continuation is within 7.001 and its imaginary extension is bounded as above.
2. The product of the one or two incident kernels in these units has modulus below $36000^2$. Truncating the Chebyshev expansion at degree 43 costs at most $2\cdot36000^2\,3.5^{-44}/(1-1/3.5)$ in sup norm by the Cauchy coefficient bound. Positive Gauss weights of total mass the panel length and exactness through degree 43 give at most twice this error times panel length.
3. Replace integrals by exact-node quadratures from left to right. At each replacement the integrated knot and the next knot both have ranges of length at most 86 in the corresponding incoming step units, by the ratio assertions. Hence the local error is below $10^{-12}$ after both integrations. All remaining exact transitions have mass at most one. The preceding quadrature mass is below 6, by induction using the same one-kernel estimate on each step (initial mass at most $2(1.601+E|N|)$). Summing over at most 24 knots costs less than $10^{-9}$. This argument uses the positive real kernels on the restricted ranges. The complex continuation is used only for approximation on those ranges.
4. The program adds $0.00002/\sqrt{d_1}$ per entrance coefficient, covering both errors.

## Floating-point allowances

These checks concern the two commands above, on IEEE binary64 with nearest rounding, ordinary correctly rounded basic operations and square root. The source avoids a library exponential. No error bound for general power or logarithm implementations is used. Their outputs merely pick knots. The actual knots, wall endpoints after padding and integration limits are regarded as exact binary numbers. Assertions check coverage conditions, step sizes, wall increments and ranges. Build without unsafe floating-point optimizations.

* In the walls, $0\le x\le y\le3$, $1-h\ge1/4$, and the only inverse square root of a time ratio in the child calculation has ratio above 0.13. In the parent correction $m\ge1/2$. Taking $2^{-52}$ per elementary operation, errors in wall values are below $10^{-10}$. For example, the two positive terms in the curvature difference are at most 4 each, each with fewer than 30 accumulated relative rounding units (all denominators are sums of positives or positive products). Taking the positive part does not amplify absolute error. Multiplication by $(y-x)^2/4\le 2.25$ and the first-step factor of four still give less than $10^{-11}$ error. Tangent numerators use sums and differences of terms of magnitude at most 3, multiplied by factors below 8. The ratio uses exact dyadic horizons and one division. Wall padding is $10^{-8}$ outward, except for the exact zero at the origin. The entrance line padding therefore changes its slope in the safe direction. In the tube start test the extra $10^{-11}$ more than covers division rounding. Clipping at seven standard deviations is padded by $10^{-11}$.
* `gauss.py` brackets all 22 roots by exact sign tests on disjoint rational intervals of radius $10^{-45}$. It checks the stored coordinates to $10^{-15}$ on $[-1,1]$ and rounds the weights upwards. For a root $x$ of $P_n$ the shifted weight is $(1-x^2)/(nP_{n-1}(x))^2$. The derivative bound used for $P_{n-1}$ is Markov's polynomial inequality. On a panel of length at most $3.501\sqrt{d_{\min}}$, the computed physical node differs from the exact node by less than $10^{-13}$ in units of either adjacent standard deviation. To spell out the bound, normalized endpoints have magnitude at most $7.001\sqrt{36}<43$ and their difference is at most 86. Forming the step, adding the panel index, multiplying and adding the left endpoint gives a conservative bound of $10^{-13}$ in these units (five roundings with unit $2^{-53}$, plus the node error).
* Thus the error in a Gaussian exponent, from arguments of magnitude below 86, is below $4\cdot10^{-11}$. In a reflection exponent $2ab/d$ the normalized gaps are below 94 by the assertions, giving error below $10^{-9}$. `falloff` on a nonnegative argument approximates the negative exponential within $3\cdot10^{-12}$ in absolute value. Clipping at 40 costs at most $e^{-40}$. The degree-six Taylor error at $|x|\le40/4096$ is at most $0.01^7/7!$. For Horner evaluation the last addition costs at most $2^{-53}$ and earlier errors are damped by $|x|<0.01$, so $3\cdot10^{-16}$ suffices before squaring. The 12 squarings amplify by at most 4097 and contribute at most $4097\cdot 2^{-53}$ more. At a boundary where a rounded gap might be slightly negative the same estimates apply in the indicated argument tolerance. Gaussian factors get $10^{-10}$ absolute padding, reflection factors $10^{-8}$. The first density also uses a gap inflated by $10^{-11}$ in physical coordinates.
* The positive weights get a further relative $10^{-10}$ to cover multiplication, division and accumulation of at most 1024 nonnegative terms per update. For comparison the usual bound $nu/(1-nu)$ with $u=2^{-53}$ is below $3\cdot10^{-13}$ for 2048 operations. The last summation has a relative $10^{-8}$ allowance. No subtraction of integrated probabilities is used. Tiny factors at large exponents are padded as above. Even allowing an absolute underflow error $10^{-300}$ per operation, a whole step amplifies absolute input error by less than $10^8$ (1024 terms, $1/\sqrt d\le1001$, weights below 10, factors below 2), and there are at most 24 steps. Such errors are absorbed by the unused entrance allowance.
* In the outer sums $z$ is a lower distance between two intervals. Endpoints $A$ have error less than $10^{-14}$, $4-A^2\ge1$, and $pq\ge3/16$. The absolute padding $10^{-10}$ in the weight factors covers rounding, including near zero and in `falloff`. The tube radius rounding is covered by the wall padding. Positive prefactors, subbox sums and final reductions have less than $10^{-7}$ relative loss, even allowing $10^7$ serial terms. Use the displayed upper bounds below, which leave more room than this and the last printed digit.

## Recorded values

GCC 14.2.0, four OpenMP workers. The displayed allowances use only the marked column from each run.

| $(N,M,K,B)$ | Root | Children | Upper bound used |
|---|---:|---:|---:|
| 256,256,0,8 | **1.369873011** | omitted | 1.371 |
| 64,128,16,8 | 1.420722114 | **0.584291245** | 0.585 |

The positive-part root charge needs finer integration. Adding the two columns of the second row would throw away the tighter bound already obtained for the root.

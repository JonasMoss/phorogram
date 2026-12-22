# Unclipped Sheather–Jones can miss the honest oracle rate

Working proof for the exact Gaussian solve-the-equation rule. It addresses
a fixed density on the line. It does not transfer automatically to binned
pairwise distances, a finite root bracket, an approximate root-finding
tolerance, or an implementation that trims the sample before pilot selection.

## 1. Rule and counterexample

Use the unbinned, diagonal-included version of the Gaussian equations in
R 4.5.2 stats::bw.SJ(method="ste"). See [Sheather and Jones (1991)](https://doi.org/10.1111/j.2517-6161.1991.tb01857.x)
and [the R manual](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/bandwidth.html).
Let φ_n be the empirical characteristic function, φ its expectation. Define

    D_j(g) = (2π)^(-1) integral |t|^j exp(-g²t²/2) |φ_n(t)|² dt, j=4,6.

These are the sums of the Gaussian fourth and negative sixth derivatives
over all ordered pairs divided by n², by Fourier inversion. Replacing n² by
n(n-1) has no effect on the exponents. Let scale converge in probability
to a strictly positive finite constant, for instance min(sd,IQR/1.349).
For fixed positive constants define

    a=c_a scale n^(-1/7), b=c_b scale n^(-1/9),
    α=c_α [D_4(a)/D_6(b)]^(1/7),   n h^5 D_4(α h^(5/7))=c_0.

The constants in the local R code are 1.24, 1.23, 1.357 and 1/(2 sqrt π).
Any measurable positive exact root works for what follows. The diagonal
terms matter in specifying the statistic.

Take the equal mixture of N(0,1) and Gamma(shape=8/5, rate=1). Its
characteristic function is

    φ(t) = [exp(-t²/2)+(1-it)^(-8/5)]/2.

Thus |φ(t)|² ~ |t|^(-16/5)/4. The density is positive everywhere, in
H^s for s<11/10 (in particular H^1.05), and outside H^(11/10).
Write β=3/5, c=1/(2 Γ(8/5)). Its only cusp is c x_+^β exp(-x) at zero.

## 2. All exact roots have the wrong scale

Let d_j denote D_j with φ instead of φ_n. Scaling in the Fourier integral
gives d_j(g) ~ A_j g^(-p_j) as g decreases to zero, with A_j>0 and

    p_4=9/5, p_6=19/5.

For E_j defined by replacing φ_n with φ_n-φ, we have
E E_j(g) ≤ const/(n g^(j+1)) and
|sqrt(D_j)-sqrt(d_j)| ≤ sqrt(E_j). All three integrals decrease in g.
At the preliminary scales the relative mean bound is O(1/(n g^(16/5))),
which vanishes. Monotonicity and scale consistency handle the random
scale by bracketing with fixed multiples. Hence, with probability tending
to one, α lies between positive constants times n^(-d), where

    d = [(19/5)/9 - (9/5)/7]/7 = 52/2205.

Balancing n h^5 (n^(-d) h^(5/7))^(-9/5) at order one gives

    H = n^(-p),   p=(1+9d/5)/(5-9/7)=1277/4550 ≈ 0.28066,
    G = n^(-d) H^(5/7) = n^(-367/1638).

We justify localization even if there are several roots. On the event
above, for h≤δH the population contribution to n h^5 D_4 is bounded
by a constant times δ^(5-9/7), by D_4 ≤ 2d_4+2E_4 (use this inequality
for the total). For the noise contribution divide (0,δH] into dyadic
intervals [u/2,u]. By monotonicity, on that event the supremum on each
interval of n h^5 E_4(α h^(5/7)) is bounded by
n u^5 E_4(c' n^(-d) u^(5/7)), with mean O(n^(5d) u^(10/7)).
The geometric sum is O(n^(5d) H^(10/7))=o(1). Thus for sufficiently
small fixed δ the equation has no root there with high probability.

For h≥K H and g=α h^(5/7)≤1, we have g≥c'G. Simultaneously for all
g in [c'G,1], D_4(g) ≥ const g^(-9/5) with high probability. Indeed on
dyadic intervals [v,2v] the relative squared-norm noise E_4/d_4 is
bounded by E_4(v)/d_4(2v), with expectation O(1/(n v^(16/5))).
Their sum is o(1) since n G^(16/5) tends to infinity. Therefore the
equation's left side exceeds c_0 for large fixed K. For g≥1 use
|φ_n(t)|≥1-|t| mean|X_i|, bounded below by 1/2 on a fixed interval
around zero with high probability. Integrating on |t|≤c'/g gives
D_4(g) ≥ const g^(-5), also sufficient. Continuity gives existence and
localization of every root between δH and KH with high probability.

## 3. The KDE fails the sufficient condition

Write f_h for the population Gaussian smoothing and g_h for its empirical
version. Plancherel and the tail of φ give

    ||f_h-f||² ~ A h^(11/5),  A>0.

The constant comes from integrating (1-exp(-u²/2))² |u|^(-16/5)/(8π),
integrable at both ends. For the random bandwidth, the Gaussian Fourier
multiplier decreases pointwise in h, so

    E sup_{h≥δH} ||g_h-f_h||² ≤ const/(nH) = o(H^(11/5)).

Hence the squared loss of the exact SJ KDE is bounded below with high
probability by a positive constant times n^(-14047/22750), about n^(-0.61745).
This is a lower bound on MISE as well. The pilot theorem alone would give
no conclusion on the histogram, so we check the projection separately.

## 4. The honest projection fails too

Let g=g_h at the selected bandwidth. Compare to an honest feasible
histogram H_c with one cell I=[0,ε h) around the right side of the cusp,
for small fixed ε. On the local scale 0≤u≤ε,

    f(hu)=f(0)+ c h^β u^β + o(h^β),
    f_h(hu)=f(0)+ c h^β m(u) + o(h^β),
    m(u)=E (u+Z)_+^β,   Z standard normal.

The expansions are uniform by the smooth normal part and dominated
convergence. If P_I f is the average of f on I, the improvement in
squared distance to the population pilot from using this average rather
than f on I, divided by c² h^(2β+1), tends to

    integral_0^ε (u^β - mean(u^β))² du
      - 2 integral_0^ε (u^β - mean(u^β)) m(u) du.

The first term is a positive constant times ε^(2β+1). The second is
O(ε^(β+2)) by smoothness of m. Since β<1 the difference is strictly
positive for a sufficiently small fixed ε. This is the key point:
the smoothed pilot rewards flattening a genuine feature of the density.

Here are details making the comparison feasible on the whole-line grid.
Round the right endpoint to the nearest mesh site. The mesh O(n^(-5/12))
is o(H), and zero is a grid site. The same argument works on the continuum.
On the selected cell the error from replacing P_I f by its empirical
height has squared norm O_p(1/(nH)) by the uniform empirical CDF bound.
Outside I use a deterministic grid of widths comparable to n^(-1/3)
formed by grouping fine cells, including the prescribed exterior bins.
If the right endpoint falls inside a group, absorb its right remainder
into the next group. Start a group at zero in the original deterministic
grid. All untouched groups have total squared error O_p(n^(-2/3)) by
the H¹ approximation and variance bounds. The single repaired group has
bias squared O(n^(-2/3)) by the same deterministic derivative bound and
sampling discrepancy squared O_p(n^(-2/3)) by the uniform empirical CDF
bound. These bounds require no independence from the selected h.
Thus H_c differs in L² by o_p(H^(11/10)) from the function equal to f
off I and P_I f on I. The pilot similarly differs from f_h by
o_p(H^(11/10)). This also holds on the core for the binned FFT pilot
with the same ideal bandwidth. Cell averaging is contractive. Moving
each observation and rounding kernel shifts by O(Δ) can alternatively
be controlled for the stochastic term via the following separate argument.

For the discretized pilot let p be the vector of infinite mesh probabilities,
p_n the empirical masses, and k_h the rounded Gaussian weights, truncated
at offsets max(1,8h) in physical units. For h in [δH,KH] eventually the
truncation is fixed at one (up to mesh rounding). The stochastic density
term A_h=(p_n-p)*k_h/Δ has E||A_h||² ≤ const/(nH), and the same holds
for h ∂_h A_h. Indeed both weight vectors have bounded absolute sum
and maximum O(Δ/H), directly from the Gaussian and its log-scale derivative.
Integrating the derivative over log h on this fixed-ratio interval and
applying Cauchy-Schwarz gives E sup ||A_h||²=O(1/(nH)).
The deterministic binning error is O(Δ) in L² by shifting and averaging
the H¹ density. Truncation is exponentially negligible.

For any exact minimizing histogram H_b, with probability tending to one,

    ||g-f||² - ||g-H_b||² ≥ const H^(11/5).

Use core norms for a fixed exterior, since H_c and H_b agree there.
By expanding the square the left side is ≤ 2 ||g-f|| ||H_b-f||.
Since ||g-f||=O_p(H^(11/10)) with a fixed high-probability upper constant,
this gives the same order lower bound on the projected risk. In particular
n^(2/3) MISE diverges on this example. An o_p(H^(11/5)) optimization
tolerance is harmless, including when the continuous infimum is not attained.

## 5. A sufficient safeguard

For deterministic L and U fixed positive multiples of log(en)n^(-1/3),
any measurable bandwidth in [L,U] has KDE MISE on H^s bounded by
O(U^(2 min(s,2)) + 1/(nL)) by the same Gaussian monotonicity and
Plancherel. The preceding log-derivative argument gives the analogous
result for the rounded kernel with a fixed buffer once U is small.
Thus bounding the selector works for every s>1. This does not prove
that every alternative to clipping must fail.

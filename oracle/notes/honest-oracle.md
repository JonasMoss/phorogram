# The intrinsic cost of empirical bin masses

Let X be n iid observations with nonconstant C¹ density f on [0,1].
Use all finite interval partitions, left closed and right open except at 1.
Write H for a histogram with heights P_n(I)/|I|, and R for the expectation
of the samplewise infimum of integrated squared error. Knots may use f and
the whole sample. Then for all sufficiently large n,

    c(f) n^(-2/3) <= R <= C(f) n^(-2/3).

The infimum is measurable since almost surely each finite partition can
be approximated by rational knots from the left preserving all memberships,
and the error converges. No existence of a minimizing partition is needed.

## Proof

Choose a closed interior interval J of length L>0 on which
0<b<=f<=B and |f'|>=d>0, possible by continuity and nonconstancy.
Pack floor(L/h) disjoint half-open blocks of length h=n^(-1/3) in J.
Fix one such block Q. Write Z(A)=P_n(A)-P(A), p=P(Q), and
v=p(1-p)/n. For large n, p<=1/2 and np(1-p)>=1.
Expanding the fourth moment of a centered binomial gives

    E Z(Q)^4 = 3 v² + v(1-6p(1-p))/n² <= 4 v².

Paley-Zygmund on Z(Q)² at half its mean gives probability at least 1/16
that |Z(Q)| >= sqrt(v/2) >= a sqrt(h/n), a=sqrt(b)/2.

For either edge strip S of length epsilon h, consider all intervals A
running from the outer edge to a point of S (including the full strip).
For these nested sets,

    E sup_A |Z(A)| <= 4 sqrt(P(S)/n).

Indeed introduce an independent copy of the sample, use Jensen to replace
the true probabilities by its empirical probabilities inside the supremum,
and independently swap each pair with probability 1/2. The triangle
inequality bounds the result by twice the expected supremum of the absolute
signed count divided by n. Conditional on the observations, ordering the
N strip observations from the outer edge gives partial sums of independent
fair signs. Doob's L² maximal inequality bounds their expected absolute
maximum by 2 sqrt(N). Jensen finishes the claim. Half-open endpoints
cause no issue since the suprema are separable by one-sided approximation.

Fix 0<epsilon<1/4 so small that 16 sqrt(B epsilon)/a <= 1/32.
By Markov the sum of both edge suprema exceeds (a/2)sqrt(h/n)
with probability at most 1/32. Thus with probability at least 1/32,
simultaneously for every left-strip point u and right-strip point w,

    |Z([u,w))| >= (a/2) sqrt(h/n).

On this event consider ANY partition. If one strip has no interior knot,
H is constant there almost everywhere. On that strip of length r, even
the best constant incurs error at least

    (1/(2r)) integral_S integral_S (f(x)-f(y))² dx dy >= d² r³/12,

by the mean value theorem. This is d² epsilon³/(12n) or more.
Otherwise take a knot in each strip. Honesty gives integral_[u,w) (H-f)
equal to Z([u,w)), so Cauchy-Schwarz gives error on Q at least a²/(4n).

Hence the integrated error for every partition dominates the sum of
the good-block indicators times min(d² epsilon³/12,a²/4)/n. Take the
infimum and then expectation. Linearity suffices even when blocks are
dependent, and floor(L/h)>=L/(2h) eventually. This proves the lower bound.

For the upper bound take m=ceil(n^(1/3)) equal bins. The integrated
squared bias is at most ||f'||_infty²/m² by Lipschitz continuity, and
the integrated variance is m(1-sum p_j²)/n <= m/n. QED.

Only the local bounds on J are needed for the lower bound. The same
event argument with the interior of a fixed J works for larger supports.
Uniform density is an exception on [0,1], with zero one-bin oracle error.

## Numerical experiment

Compile sim/honest_oracle.cpp with g++ -O3 -fopenmp and redirect stdout
to sim/oracle_runs.csv. Run Rscript sim/oracle_summary.R from oracle project root. Both densities use paired uniform quantiles. Each of 120 independent
replicate streams supplies fresh draws for each n. Grids have n/2, n, 2n
intervals. All bin counts are eligible. Ties within 1e-14 locally favor
fewer bins. Exact interval integrals use the midpoint expansion of f.
Stopping the backward scan is safe because the minimum squared error of
a constant cannot decrease when the interval grows. Every grid sequence
also has the cube-root upper bound by rounding equal-width knots.

Log-log slopes use six arithmetic means, with delta-method Monte Carlo
standard errors. They describe this sample range only. The theorem concerns
risk and gives no upper exponent for the number of selected bins.

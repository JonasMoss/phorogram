# Gaussian pilot and the sharp honest histogram on the line

This is a proposed whole-line extension of [the compact proof](sharp-honest-oracle.md)
with the [H¹ localization argument](note-pilot.md). Use iid observations,
known domain R, Lebesgue integrated squared error, and locally finite partitions
into finite-length intervals. Use empirical heights throughout. Only occupied
bins need storage. The claims are pointwise in a fixed density.

## Why change domains?

For reflection on [0,1], already f(x)=1/2+x gives bias at x=b u near zero
equal to b E(|u+Z|-u) up to exponentially small opposite-end contributions
for bounded u and standard normal Z. Thus integrated squared bias has a
positive order b³ boundary contribution. With b proportional to n^(-1/5)
this is n^(-3/5). The even periodic extension of an H² function belongs to
H² precisely when both endpoint derivatives vanish. The bandwidth in the
bounded note only seeks o(n^(-2/3)), a weaker requirement than H² rate
optimality.

## Local optimization plus ordinary tails

Put h=n^(-1/3), M=ceil(n^(1/12)), k=ceil(n^(5/12)). On [-M,M] allow
knots on the mesh Δ=1/k, requiring all integer knots. Optimize separately
on each unit interval. On both tails use cells of width h starting at ±M.
Let R_n^all and R_n^grid denote expected samplewise oracle infima on the
line and over this restricted family, respectively. The general infimum
is measurable by taking rational finite cores and rational internal knots
with regular unit tails: any finite-loss competitor can be approximated
by cutting at distant existing knots beyond all observations, changing
only zero heights outside, then approximating finite knots from the left.

For every density f in H¹(R),

    lim n^(2/3) R_n^all = lim n^(2/3) R_n^grid
      = C integral_R |f f'|^(2/3).

The integral is finite by Hölder, at most ||f'||_2^(2/3).
For a lower bound restrict to [-A,A], A a fixed positive integer, cutting
at unit boundaries and dropping the discrepancy terms of boundary pieces.
Use the free lower bound in the local proof. Its blocks have the original
unconditional probabilities and sample size, so no renormalization is needed.
For the upper bound use the pinned proof separately on each of those
finitely many units. The mesh is o(h). On the remaining core units use a
deterministic grouping of the k cells into ceil(1/h) nearly equal groups.
Their lengths lie between h/2 and 2h eventually. The exterior tail cells
also satisfy this. The whole expected exterior contribution after scaling
by n^(2/3) is at most

    4 integral_{|x|>A} |f'|² + 2 integral_{|x|>A} f.

Indeed the squared bias in a bin of width w is at most w² integral_bin |f'|²,
and its integrated variance is at most P(bin)/(nw). Let A tend to infinity.
This uses no moment assumption. It also shows the expanding core could
grow arbitrarily slowly as long as it tends to infinity and the other
mesh and complexity conditions are met.

## Pilot and projection

Use the ordinary Gaussian KDE with deterministic b. Write r=min(s,2).
On R its MISE is O(b^(2r)+1/(nb)) by Plancherel, using
|1-exp(-b²ξ²/2)| ≤ const (b|ξ|)^r, and the integrated variance bound
||K||²/(nb). For H² and b=c n^(-1/5) this gives O(n^(-4/5)).
The same bandwidth suffices for the sharp histogram if s>5/3.
For every fixed s>1 use b=c log(en)n^(-1/3), giving o(n^(-2/3)).
Here c>0 is a fixed length scale. The latter choice is for adaptation of
the histogram, not for optimal KDE estimation. A scale based on the sample
standard deviation needs separate tail control and is not required.

Let g be the pilot and pick the feasible empirical histogram minimizing
distance to g on the core. Outside the core every feasible histogram
coincides. By the triangle inequality, taking the joint L² norm over
samples and space, the root MISE lies between sqrt(R_n^grid) and

    sqrt(R_n^grid) + 2 sqrt(E ||g-f||²_core).

Thus the feasible rule attains the constant for s>1. Only the core pilot
error matters. Use actual empirical counts for heights, including tails.

## A linearly bounded implementation

Tabulate on the same mesh over [-M-1,M+1], using all n as denominator,
including observations outside the buffer. Compute pilot masses by a
zero-padded FFT convolution with the law of a N(0,b²) displacement rounded
to the nearest mesh multiple. Use the differences of Gaussian CDF values
for the weights. Keep offsets up to one unit on each side, without
renormalizing. On the core this is exactly the estimator obtained on
the infinite mesh with those truncated weights. No artificial reflection
or wraparound is introduced. The missing kernel mass is exponentially
small in 1/b². The integrated variance is O(1/(nb)) since the largest
weight is O(Δ/b), and any single-observation density contribution has
integral at most one. In expectation the shifts commute with cell averaging.
Rounding shifts and taking cell averages add O(Δ ||f'||_2) in L² norm
by the translation and cell Poincare inequalities. Hence the additional
squared error O(Δ²) is negligible even relative to n^(-4/5).

There are O(Mk)=O(n^(1/2)) FFT cells. Unit-wise shortest paths use
O(M k²)=O(n^(11/12)) operations. Tabulation and sparse tail counting
cost expected O(n) under constant-time hash operations and a real-arithmetic
indexing model. Reporting sorted occupied tails may cost extra. Arbitrarily
large floating-point indices require care. M and k are illustrative choices,
not tuning recommendations. The [whole-line implementation and study](../sim/whole/README.md) use a single core search and also test the effect of mandatory unit knots.


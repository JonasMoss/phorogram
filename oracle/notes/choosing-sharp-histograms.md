# Choosing among sharp empirical histograms

Working corollaries of [full-sample counts](full-sample-counts.md).
Use either domain and any one proven pilot $g$ satisfying
$\mathbb E\|g-f\|^2=o(n^{-2/3})$. Norms are in $L^2$.

## An observable class with no list-size restriction

Compute $b_n=\min_{H\text{ on the benchmark grid}}\|H-g\|^2$ by shortest
path. The pilot norm cancels in comparisons. For any nonnegative random
$\delta_n$ with $\mathbb E\delta_n=o(n^{-2/3})$, admit every empirical-mass
histogram satisfying
$$
 \|H-g\|^2\le b_n+\delta_n .
$$
Candidates may use off-grid knots and be proposed after seeing the data.
The grid winner ensures the set is nonempty. On the line use the paper's
admissible partitions. Testing the true grid oracle and using the triangle
inequality gives simultaneously
$$
 \|H-f\|\le \sqrt{L^*_{\rm grid}}+2\|g-f\|+\sqrt{\delta_n}.
$$
By Minkowski and the unrestricted oracle lower bound every measurable
choice is sharp. This gives no finite-sample guarantee on the gap to
the unknown oracle. A simple choice is $\delta_n=n^{-2/3}/\log(en)$.
A dynamic program indexed by bin count and endpoint finds the fewest
bins among accepted grid paths. Alternatively test any proposed histogram
and fall back to the grid winner.

To ensure many distinct outputs, take the finite family of refinements
of a sharp grid path from [007's report](../reviews/full-sample-007.md).
The expected maximum loss has the same leading constant as the oracle.
By the triangle inequality in both directions the expected maximum
squared distance to $g$ has that same constant, as does $\mathbb E b_n$.
Thus we may enlarge the slack to include the entire family by taking
the maximum of the old slack and
$\max_{H\text{ in family}}\|H-g\|^2-b_n$. The difference is nonnegative
since these paths lie on the grid. It is observable and has expectation
$o(n^{-2/3})$. The enlarged band inherits the multiplicity of the family.

## A one-pass simplicity penalty on the unit interval

Minimize $\|H-g\|^2+\lambda_n m(H)$ over the fine grid, where $m$ counts
all bins or just occupied bins, and $0<\lambda_n=o(1/n)$. Add the penalty
per edge (or per occupied edge) in the same shortest path. Then the selected
histogram attains the sharp risk and $\mathbb E m=o(n^{-2/3}/\lambda_n)$.

Indeed let $G$ be the fine power-of-two resolution in the full-sample
construction. Choose a dyadic divisor $D$ of $G$ by rounding down
$n^{1/3}\min\{(n\lambda_n)^{-1/2},(G/n^{1/3})^{1/2}\}$ to a power of two.
Then $D/n^{1/3}\to\infty$ and $\lambda_n D=o(n^{-2/3})$. The $D$-grid
oracle has sharp risk by the local limit proof and at most $D$ bins.
Its expected squared distance to $g$ has the same leading constant by
Minkowski. Adding $\lambda_n D$ gives an upper bound on the expected
penalized minimum. The expected unpenalized minimum on the $G$-grid
already has that constant by the same comparison of distances.
Sandwiching gives both assertions. The risk conclusion is simultaneous
over all possibly data-chosen penalties between zero and a deterministic
$o(1/n)$ envelope, by using the envelope in the upper bound. The count
conclusion uses a fixed positive sequence.

For $\lambda_n=1/[n\log(en)]$ this gives $o(n^{1/3}\log n)$ expected bins.
Any diverging positive factor works in place of this log. In contrast
the worst-case refinement log in [the large-list note](large-pilot-class.md)
has a counterexample.

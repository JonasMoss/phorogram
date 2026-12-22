# A simple pilot for the honest histogram note

## Proposed scope

Known support [0,1], iid observations, fixed nonconstant density
f in H^s([0,1]) for some s>1, integrated squared loss. Normalize an
arbitrary known finite interval to [0,1]. This is pointwise in f.
The uniform law has a zero one-bin oracle risk, so use an additive
limit there. The smoothness threshold is sufficient, not necessary.

## Extending the local proof from C¹

The [oracle proof](sharp-honest-oracle.md) extends to H¹ in one dimension.
Use the absolutely continuous representative. For fixed rescaled block
length T and almost every x, take the block containing x. If x is a
Lebesgue point of f' and |f'|², the rescaled functions g_n converge to
t f'(x) in H¹ and uniformly. Indeed their initial value is zero and
the squared derivative error is bounded by a constant times the mean of
|f'-f'(x)|² on the block plus a term tending to zero from the length ratio.
The same applies to snapped blocks when the grid mesh is o(n^(-1/3)).
For merging small pieces use B_g(I) ≤ |I|² integral_I |g'|², so the
aggregate loss increase is at most O(delta²) times the bounded rescaled
derivative energy. No uniform Lipschitz constant is needed.

In the global step integrate the piecewise constant expected scaled block
cost per rescaled length over x. Since h=n^(-1/3), a block of length hT_n
multiplies the expected n-scaled cost by h after division by T_n.
The one-piece bound is at most a T-dependent constant times
1 plus the block average of |f'|², since f is bounded. These averages
converge in L¹ to |f'|² by continuous approximation and L¹ contraction.
Uniform integrability therefore replaces uniform convergence of block
expectations. The final large-T domination uses |f'|²+f as before.

## Reflected Gaussian pilot and exact count projection

Take G the next power of two at least 4 sqrt(n), Δ=1/G. Use

    b = 0.34 sd(X) log(e n) n^(-1/3).

The multiplier is a practical choice. At n=256, 4096 and 65536 the
bandwidth is about 1.06, 1.04 and 0.94 times sd(X) n^(-1/5), respectively.
Mirror the G empirical cell masses to a vector of length 2G. Smooth by
circular convolution with weights proportional to exp(-d²/(2b²)), d the
periodic grid distance on the length-two circle. Keep the first G masses.
They sum to one by reflection. Call the resulting step density g.
Use exactly the empirical counts when computing every candidate height.
Only candidate probabilities for the target come from g. Writing
p=P_n(I), the edge cost is p(p-2 integral_I g)/|I|, up to a global
additive constant. Minimize by a shortest path. Counting, smoothing and
optimization take O(n+G log G+G²)=O(n) time, O(G) auxiliary memory.
The FFT concerns the pilot alone.

For the deterministic bandwidth b0 using population sd, even periodic
reflection puts f in periodic H^r for 1<r<min(s,3/2). One elementary
justification is that the reflected derivative is an odd extension.
For 0<α=r-1<1/2 its cross-boundary fractional seminorm is controlled by
the integral of |f'|² times distance-to-boundary^(-2α). This is finite
by Hölder and the one-dimensional Sobolev embedding applied with a
slightly larger exponent β in (α,min(s-1,1/2)). The derivative is
in L^(2/(1-2β)) and the weight in L^(1/(2β)).

Cell averaging commutes with the discrete shift mixture and contracts
L². By symmetry, the kth Fourier multiplier differs from one by at
most a constant times min(1,k² b0²), since the second moment of the
discrete kernel is O(b0²) when Δ=o(b0). The integrated squared bias is
O(b0^(2r)+Δ²) by Parseval and the cell-averaging inequality. The
variance is O(1/(n b0)) by independence, since the one-observation
smoothed density has mass 1 and height O(1/b0).

Replacing b0 by b costs at most O(1/(n b0)) in expected squared distance.
On [b0/2,2b0] the derivative of the normalized kernel weights in log b
has absolute sum O(1) and maximum O(Δ/b0), by differentiating and using
Gaussian moment bounds. Thus the empirical smoothed density derivative
has L² norm O(b0^(-1/2)), uniformly over samples. The sample variance
has MSE O(1/n), and the population variance is positive. Outside this
range the probability is exponentially small by bounded sample moments
and Hoeffding, and the squared norm of any grid density is at most G.
No independence of bandwidth and observations is required.

Consequently MISE(g)=O(b0^(2r)+Δ²+1/(n b0))=o(n^(-2/3)).
The triangle inequality sandwiches the projected root MISE between the
grid oracle root MISE and that quantity plus twice the pilot root MISE.
Hence n^(2/3) times projected MISE tends to C integral (f |f'|)^(2/3).
The conventional n^(-1/5) scale alone does not justify this result for
all s>1. Even the reflected linear example has squared boundary bias
of order b³, from O(b) pointwise bias across a strip of width O(b).

## Compact example

Run [note_pilot.R](../sim/note_pilot.R) from the oracle project root. Seed
14903, 200 replicates per row, exact integrated errors. The grid oracle
uses the true CDF on the same samples. The equal-width benchmark is the
minimum exact MISE among deterministic equal-width histograms. The table
uses 1000 times MISE, with Monte Carlo standard errors in parentheses.

| Density | n | Best equal | Projected KDE | Grid oracle |
|---|---:|---:|---:|---:|
| 0.5+x | 256 | 16.62 | 12.10 (0.61) | 5.23 (0.25) |
| | 4096 | 2.962 | 1.471 (0.047) | 0.909 (0.028) |
| | 65536 | 0.491 | 0.211 (0.004) | 0.153 (0.003) |
| 1+0.7 cos(2πx) | 256 | 38.56 | 23.90 (0.76) | 15.54 (0.56) |
| | 4096 | 6.560 | 2.497 (0.066) | 2.224 (0.061) |
| | 65536 | 1.063 | 0.349 (0.006) | 0.331 (0.005) |

This illustrates finite-sample gaps and does not estimate C directly.

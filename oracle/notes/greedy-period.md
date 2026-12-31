# Does greedy risk remember the starting scale?

Exploratory numerical study and a comparison theorem on paper. The [phase-dependent limit](greedy-risk.md) remains a research draft. All statements about its continuous profile below assume that limit. The finite-mesh experiments and the midpoint comparison stand on their own.

## Which symmetry would make the profile flat?

For standard Brownian input, let $C(l)$ be the expected final cost per unit length of a greedy tree started on $[0,l]$. Write $g(l)=C(l)-1/l$. The subtracted term is the expected cost per length of the root mass error, unchanged by partitioning. Hence $0\le g(l)\le l^2/12$. Put
$$
d(t)=g(2^t)-g(2^{t-1}).
$$
If $C(2^{j+s})\to P(s)$ uniformly in $0\le s\le1$, each Fourier coefficient satisfies the exact identity
$$
\widehat P_k=\lim_{m\to\infty}\int_{-m}^{m}d(t)e^{-2\pi i k t}\,dt .
$$
Shift the second term by one, cancel the overlap and use the small-length bound. No absolute integrability assumption is needed. This identifies what exact cancellation would require: the octave-to-octave change must have vanishing transform at **every** nonzero integer frequency. Smooth transitions across scales could make the coefficients small. Smoothness alone does not force those zeros.

Brownian scaling changes the relative weight of approximation and noise. Doubling the interval approximately adds a generation, whereas multiplying its length by $\sqrt 2$ does not. There is no obvious invariance under the latter operation. Further, the large-scale cut displacement estimated in the draft is $O_P(l^{-1})$ in position, or $O_P(l^{-2})$ relative to length. Accumulating these errors along the large dyadic ancestors gives a summable scale of perturbations. The usual argument that many random split fractions mix a logarithmic phase to uniform would require additional work here. Losing dependence on the endpoints in the draft's coupling does not imply losing dependence on the nominal dyadic grid.

The density average also does not provide exact cancellation. Under (1) of the draft, each harmonic in the normalized linear-density coefficient is multiplied by
$$
\frac{(3/2)^z-(1/2)^z}{z\int_0^1 f^{2/3}},\qquad
 z=5/3-2\pi i k/(3\log 2).
$$
The magnitude is 0.6661 at frequency one, 0.2696 at two and 0.2457 at three. None vanishes. A uniform random log starting scale, on the other hand, kills all nonzero harmonics exactly.

## A nearby rule with genuine periodicity

Only allow the midpoint, and split if and only if it improves the loss. This is a different rule. In this model Brownian input, the cubic cost, adaptation to the data and the stopping test coexist with a provably nonconstant limiting coefficient.

At length $l$ the midpoint gain is $l^3/16-Z^2$, with $Z$ a standard normal Haar coefficient. The coefficients attached to the deterministic dyadic tree are independent, including the root total increment after standardization. Put $t=l^{3/2}/4$, $p=\Pr(|Z|<t)$ and $d=2t\phi(t)$ with $\phi$ the standard normal density. The exact recursion for the expected midpoint cost per length is
$$
C_m(l)=(1-p)(1/l+l^2/12)+p C_m(l/2)-d/l.
$$
Indeed, removing root noise, the two child subtrees contribute $p(C_m(l/2)-2/l)$ per unit length. The split noise contributes $E[Z^2;|Z|<t]/l=(p-d)/l$. This independence argument does not transfer to the best cut, which explores possible child interiors before choosing their parent cut.

The doubling differences have an absolutely summable tail. From $1/l\le C_m(l)\le1/l+l^2/12$ and the normal tail bound $1-p\le d/t^2$,
$$
|C_m(l)-C_m(l/2)|\le d\left((3/l+5l^2/48)/t^2+1/l\right).
$$
For $l\ge32$ this is bounded by $l^2e^{-l^3/32}$, so subsequent doublings starting at 16 or 21 cost less than $10^{-30}$ in total. The [interval calculation](../sim/greedy/midpoint.py) starts 15 halvings below each root with the unsplit bounds above. To avoid cancellation it sums
$$
p=d\sum_{j\ge0}\frac{t^{2j}}{(2j+1)!!},
$$
obtained by integrating the normal density or differentiating the series. After term 700 the omitted sum is smaller than the last term since the next ratio is below $1/2$ and decreasing. Outward-rounded interval arithmetic gives
$$
0.72379<\lim_j C_m(16\cdot2^j)<0.72380,
\qquad
0.72028<\lim_j C_m(21\cdot2^j)<0.72030 .
$$
Thus the ripple exceeds 0.0035 peak to trough for this rule.

**Lean.** [`midpoint_wave`](../lean/RandomCuts/Wave.lean) proves that both limits exist, that the first is at least 0.72379 and the second at most 0.7203, and that they differ by at least 0.0035. The recursion is [`mid_step`](../lean/RandomCuts/Midpoint.lean). The numbers are [checked as rational inequalities](../lean/RandomCuts/Steps.lean) by the kernel, from lengths 1/8 and 21/128 on. The upper bound on the first limit and the lower bound on the second are not in Lean.

The calculation provides a counterexample to a general scaling explanation for flatness, not a lower bound on the amplitude for unrestricted splitting.

## A more sensitive experiment for the best cut

Use standard Brownian increments on a mesh of $r$ cells per unit. In replicate $i$ draw one uniform $U_i$ and use the eight log phases $(j+U_i)/8$, $j=0,\dots,7$. The horizons are $B$ times two to these powers, rounded to mesh points, with $B$ a power of two. Jitter avoids locking every replicate to the same eight phases. Every tree in the replicate uses a prefix of **the same path**.

1. Grow each tree normally using its whole horizon. Keep the common interval $[8,B-8]$ for scoring only. A leaf contributes in proportion to its overlap, i.e. its bin-averaged cost density is integrated over that region. The same increments then drive all eight scores. This also trims the forced endpoints. It does not erase ancestral effects or prove that the trimmed statistic has reached the asymptotic profile.
2. Compute separately the approximation part $l^3/12$, the mass part $(\Delta W)^2/l$, their sum, and the weighted number of leaves with $l>1/2$, each divided by the common length. Also retain the full-horizon loss as a diagnostic.
3. For replicate $i$ and score $Y$, estimate the cosine and sine vector by the real and imaginary parts of
$$
Z_{ik}=\tfrac{2}{8}\sum_j(Y_{ij}-\bar Y_i)e^{2\pi i k s_{ij}}.
$$
Here $s_{ij}$ is the actual log phase after rounding. Without rounding, frequencies 1–3 annihilate the within-path mean exactly, and averaging over the jitter integrates the Fourier coefficient over the octave. With rounding this is a finite-mesh contrast. Its magnitude is the amplitude, half the peak-to-trough swing of that harmonic.
4. Use the sample covariance of the replicate vectors divided by the number of independent paths. The primary diagnostic is the joint two-coordinate Wald test for the first harmonic of **total** trimmed cost. A conservative pointwise 95% upper confidence limit on amplitude adds $\sqrt{5.9915\lambda_{\max}}$ to the norm of the vector estimate, where $\lambda_{\max}$ is the larger covariance eigenvalue. These are Monte Carlo intervals at fixed settings. They do not include finite-length or discretization error. Component and higher-frequency tests are exploratory, with no multiplicity adjustment.
5. In a separate check, use the same base length, same jitter and nested increments on four grids. This isolates mesh effects from horizon effects. Uncertainty for a mesh difference is computed from within-path differences.

## Results

[Replicate-level method and reproduction commands](../sim/greedy/README.md) · [All estimated contrasts and standard errors](../sim/greedy/harmonics.csv)

![The 95% ellipses cover the zero vector for loss but miss it for long-bin counts](../sim/greedy/harmonics.png)

For total trimmed cost these are estimates of the first harmonic. The final column is the reduction factor in RMS standard error relative to eight independent path draws per replicate at the same lengths, estimated from the marginal phase variances.

| Cells/unit | Base length | Paths | Mean | Amplitude | 95% upper | Joint p | SE reduction |
|---:|---:|---:|---:|---:|---:|---:|---:|
|32|512|16,000|0.32815|0.000036|0.000134|0.667|2.76×|
|64|1,024|18,000|0.31582|0.000036|0.000101|0.406|2.74×|
|128|256|7,000|0.30617|0.000163|0.000380|0.182|2.68×|

The 64-cell run has the most information. Its upper limit implies a first-harmonic peak-to-trough swing of at most about **0.064% of its mean** at nominal 95% confidence. The analogous joint p-values at frequencies two and three were 0.146 and 0.105. The full-horizon first-harmonic upper limit was 0.000109. These results cannot establish a common limit across all phases. They are insensitive to some small or high-frequency signals and apply to the particular horizons and meshes tested.

There are two useful cross-checks.

* **Two terms in the loss.** At 64 cells/unit, in millionths, the sine coefficients were $-40.7\pm17.7$ for approximation error and $+74.3\pm25.8$ for mass error, totaling $+33.6\pm26.4$ (one SE). At 32 they were $-61.7\pm26.5$ and $+94.8\pm39.2$. At 128 they were $-96.9\pm57.2$ and $-10.4\pm83.7$. Partial cancellation is plausible, but its persistence and exactness are unproved.
* **Long bins are a positive control.** The amplitude for bins longer than half a unit was 0.00115, 0.00090 and 0.00061 respectively at 32, 64 and 128 cells/unit. Each joint test gives $p<0.0001$. The sign of the cosine coefficient flips. A separate 3,000-path experiment at fixed base length 256 using nested grids found a change from 32 to 256 cells/unit of $(+1405,-338)$ millionths, SE $(229,233)$ millionths, for these counts. The corresponding total-loss change was $(-13,+2)$ millionths, SE $(45,46)$ millionths. These are changes in the first harmonic, not changes in the means. Even on the 256 mesh the count harmonic was visible ($p=0.0063$). The threshold is discrete on every grid, so this is evidence about the finite-mesh tree, not proof for continuous knots.

**Interpretation.** There is no convincing signal in total risk at the present resolution. A single coefficient near 0.29 remains a useful practical summary. A mathematical claim of constancy would need a further identity. Conversely a claim of nonconstancy needs a signal surviving independent replication and a controlled passage to continuous cuts. The most informative numerical follow-up would use the high-precision 64 mesh as a control variate for paired harmonic differences at much finer resolutions, with the same horizons and endpoint trimming.

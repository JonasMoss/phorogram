# Expected bit costs for the ramp oracle

Take $n>0$ iid observations on $[0,1]$ with sampling density bounded almost everywhere by $M$. The target is $2x$. We want the exact ordered counts of the occupied bins, using binary prefixes of the observations. Each occupied count is positive. Their number gives both $m^-$ and $m^+$ on success.

**Proof status.** Lean bounds the expected number of input digits for any accurate rational loss solver. There is also an [executable search](../lean/LinearZero/RampProposals.lean). Lean verifies its path selection and a polynomial bound on specified arithmetic costs at each precision. The [expected cost theorem for that search](../lean/LinearZero/RampExpectedOracle.lean) still assumes that the rounded proposals contain a sufficiently good path. A full running time bound also requires charging the remaining operations of the implementation.

## How many bits of the sample?

At round $j=0,1,\ldots$ set
$$b_j=58+\lceil\log_2(n^{26})\rceil+j,\qquad
s_j=(327680000\,n^{14}2^j)^{-1},\qquad
e_j=s_j/(160000\,n^9).$$
Use $Y_i=2^{-b_j}\lfloor 2^{b_j}X_i\rfloor$ and $\tau=2^{-b_j}$. The [prefix lemmas](../lean/LinearZero/RampReadBits.lean) give $\tau\le e_j/(16\cdot256 n^3)$ and $\tau\le e_j/8$. Each retry extends each prefix by a single digit. A common denominator for the centre and all shifted queries is at most $2^{2b_j}$.

The [round](../lean/LinearZero/RampOracleRound.lean) rejects immediately if any spacing, including at the domain ends, is at most $s_j$. Otherwise evaluate the centre once and each of the $2n$ shifts. The contract `Adaptive.Sound` requires a feasible partition with the returned composition and reduced loss $U$ between the optimum and the optimum plus $\tau$, on distinct interior rational inputs. The reduced loss omits $4/3$. The [integer test](../lean/LinearZero/RampTestBits.lean) accepts just when every coordinate satisfies
$$2U(Y)+2\tau < U(Y+s_j u_i)+U(Y-s_j u_i)+8e_j,$$
where $u_i$ on the right denotes a coordinate vector. On acceptance, every optimum at the true input has the returned composition.

Let $T$ be the first accepting round. The [stopping proof](../lean/LinearZero/RampExpectedRead.lean) uses [force separation and the rejection bound](ramp-gap.md) to show $\Pr(T>j)\le 2nM2^{-j}$. It needs no independence between rounds. For any integer $J\ge0$ with $2nM\le 2^J$, summing the trivial bound for $j<J$ and the geometric tail thereafter gives $\mathbb E T\le J+2$. Lean counts all reached rounds, including round zero and the successful one. It proves

$$\mathbb E[\text{input digits}] \le n(b_0+J+2),\qquad
\mathbb E[\text{loss calls}] \le (2n+1)(J+3).$$

The second bound allows a full batch even when the spacing test skips it. For $n=100$ sampled from the ramp, $M=2$, $b_0=231$ and $J=9$ suffice. The expected input is at most **242 bits per observation**, or 24,200 bits altogether. The expected number of loss calls is at most 2,412. These are upper bounds. The input model charges for the digits read and assumes access to them. The procedure can run forever at an exceptional tie.

## What does a loss call cost?

Write $D$ for any common denominator of a rational query, $t$ for its binary length and $z=n+b+t+1$. The [query theorem](../lean/LinearZero/RampQueryCost.lean) lets us charge a price depending on the actual rational arguments. If each call costs at most $Cz^d$ on admissible queries, its total expected charge through acceptance is at most
$$(2n+1) C 3^d (A+1+J)^d(1+J+\mu_d),\qquad
A=n+b_0+2,\qquad \mu_d=\sum_{j\ge0}(j+1)^d2^{-j}.$$
The [moment](../lean/LinearZero/RampGapTail.lean) is finite for every fixed $d$. This transfer uses $t\le 2b+1$ for every query. The sampling assumption enters through the stopping bound alone.

The following steps have separate proofs.

| Operation | Lean result |
|---|---|
| [Candidate scan](../lean/LinearZero/RampScanBits.lean) | Reusing each trace for all its prefixes gives at most $(2n+1)(864n^2+1)n$ trials with at most $n+1$ points per trial. The scan operands have magnitude width at most $31+8\,\mathrm{size}(n)+t$ before cross products. After sorting, two adjacent observations suffice for each interior trial. |
| [Anchored runs](../lean/LinearZero/RampBisectBits.lean) | The integer and rational traces agree. At most $b+18+5\lceil\log_2 n\rceil$ intervals are visited. A width of $5(b+23+7\lceil\log_2 n\rceil+t)+1$ bits suffices for integer magnitudes. |
| [Proposals](../lean/LinearZero/RampProposals.lean) | Use the [counts of the generated edge](../lean/LinearZero/RampRunJobs.lean) to set the masses and squared-height offsets. For a run leaving the origin try zero, the first observation when possible, and a free start. The [free calculation](../lean/LinearZero/RampExpectedOracle.lean) uses one batch of square roots at squared first height $2p_1$. There are at most three proposals per edge. |
| [Loss arithmetic](../lean/LinearZero/RampLossBits.lean) | For grid denominator $H$, unreduced numerators and denominators of path losses have at most $B+1$ magnitude bits for $B=n(3+2\,\mathrm{size}(n)+2\,\mathrm{size}(H))$. Cross products take at most $2B+1$. Empty intervals add zero. Signed integers also need a sign bit. |
| [Path selection](../lean/LinearZero/RampPathBits.lean) | For $m$ checked arcs the table has at most $m+1$ rows per layer and reads at most $(n+1)(m+1)^2$ predecessor entries. Each row has at most $2n+1$ knots. The cheapest path to a shared endpoint suffices because appending a fixed run adds the same loss. |
| [Integer probes](../lean/LinearZero/RampTestBits.lean) | The executable strict comparison agrees with the rational one, including at equality. The [comparison charge](../lean/LinearZero/RampExpectedBits.lean) is $nW_j^2$ per reached round with $W_j\le100(n+b_j+1)^2$. |

The [arithmetic charge](../lean/LinearZero/RampBitWork.lean) uses a common width $W\le300z^2$. It assigns $W^3$ to a group of scan or width operations, allowing binary search for a square root with schoolbook multiplication. It includes both anchored attempts and the free evaluation even when some can be skipped. The [path charge](../lean/LinearZero/RampExpectedPath.lean) assigns $(4n+4)W^2$ per predecessor entry and one extra entry for the selected path. The bounds are deliberately loose.

[GridPath.charge_bound](../lean/LinearZero/RampExpectedOracle.lean) proves the sum of these per-query charges is at most $Cz^{16}$ with $C=3\cdot70000\cdot300^3+8\cdot11000^2\cdot300^2$. This bound does not assume accuracy. Under the coverage condition below, `GridPath.expected_oracle` combines the transfer at $d=16$ with the input and integer probe charges. It also proves almost sure exact recovery at the first acceptance. The exponent describes the chosen accounting and has no claim to sharpness.

## Where the formal proof stops

1. **Coverage of rounded paths.** The [checked solver](../lean/LinearZero/RampGridSolver.lean) tests every proposed arc for increasing positions, admissible cumulative counts and progress. A successful path gives a feasible histogram. Its accuracy follows from `GridPath.Covers (GridPath.generate hn)`. For every distinct interior rational sample and precision $b$, at least one checked path must have loss within $2^{-b}$ of optimal. The [candidate theorem](../lean/LinearZero/RampScan.lean) concerns exact runs. To bridge the gap, track the suffix error, projection onto each count interval and final downward rounding on the grid $H=2^{11+\lfloor\log_2 n\rfloor+b}\operatorname{lcm}_i\operatorname{den}(Y_i)$. Show that a rounded optimal path survives the filter, then sum the loss errors. Existence of a small rational witness alone does not prove that this generator finds one.
2. **Full bit cost.** The charge counts specified arithmetic routines. In particular the scan charge uses the shared trace, proved to give the same records as the generator. The executable graph definition can recompute prefixes. A full implementation bound must account for the chosen scan, graph construction and sorting, projections, feasibility filtering, data movement and the implementation of the arithmetic primitives. The [paper argument](ramp-runs.md) gives a polynomial algorithm. The Lean theorem does not yet bound the running time of the entire executable.

See [the computation overview](ramp-computation.md) for the build commands, [axiom checks](../lean/LinearZeroCheck.lean) and [executable examples](../lean/LinearZeroRun.lean).

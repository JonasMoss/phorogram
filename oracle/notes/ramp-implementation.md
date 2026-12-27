# Expected bit complexity of the ramp implementation

For $n>0$ independent observations from a common density on $[0,1]$ bounded almost everywhere by $M$, choose $J=\lceil\log_2(2nM)\rceil$. With binary prefix access, the ramp algorithm returns the exact occupied composition almost surely. Its length gives both $m^-$ and $m^+$. The expected number of bit operations in the model below is

$$O\big((n+1)^{12}(n+1+J)^{10}(1+J)\big).$$

For fixed $M$ this gives $O(n^{22}\log(2n))$. The exponent allows independent decoding, quadratic sorting and exhaustive predecessor searches. It is a conservative upper bound. The algorithm does not need $M$ or $J$. It need not terminate on a tie between compositions. Exact real cut locations and worst-case exact decisions are separate problems.

**Proof boundary.** [Lean](../lean/LinearZero/RampMeterExpected.lean) proves the output and expected charge of the executable metered schedule. The conversion from that charge to bit operations is a paper proof below, specifying how to implement the finite sets, arithmetic and data movement. A machine semantics for these operations and a verification of compiled Lean runtime costs are outside the theorem. This analysis also excludes the separate Python screening optimizations.

## What Lean counts

Write $b=58+\lceil\log_2(n^{26})\rceil+j$ at round $j$, and $z=n+3b+2$. A local unit has normalized price $z^{10}$. Each routine returns its value and a natural number. The following bounds hold before taking expectations.

* [Graph construction](../lean/LinearZero/RampMeterGraph.lean) uses $(r+1)^2$ units for batches of size $r$ requiring duplicate removal or sorting. It counts the product before removing duplicate keys, checks all keys, sorts the surviving edges, generates proposals and checks every raw arc. Each of the sizes in `sizes`, increased by one, is at most $B=11000(n+1)^5$.
* [Path search](../lean/LinearZero/RampMeterPath.lean) visits each predecessor list once per arc per layer. It charges skipped entries, recomputing losses, copying selected rows and the terminal scan. For $f$ legal arcs, `finish_spec` bounds this by $7(n+1)(f+1)^2$ units.
* [A round](../lean/LinearZero/RampMeterRound.lean) first checks spacing. On success it calls the solver once at the center and twice per coordinate. Each query costs at most $L=16(n+1)B^2$ units. The round costs at most $R=n+2+(2n+1)L$ units, including the probes and final answer. An early spacing failure costs one unit. `attempt_eq` proves equality with the original round, including the ordering used to resolve equal losses.
* [The stopped sum](../lean/LinearZero/RampMeterExpected.lean) charges the units actually returned times $z^{10}$. `stops` includes the first passing round. `measurable_total` and `expected_total` apply to this input-dependent sum. With $A=n+b_0+2$ and $K=\sum_{i\ge0}(i+1)^{10}2^{-i}$, its expectation is at most
  $$3^{10}R\big[A^{10}+(A+1+J)^{10}(J+K)\big].$$
  Indeed $z\le3(A+j)$ and the probability of reaching round $j+1$ is at most $\min(1,2nM\,2^{-j})$ by the [gap argument](ramp-gap.md). Summing uses no independence between rounds.

## Implementing one unit

Use a bit-cost RAM with sequential scratch tapes for arithmetic. Transferring a block costs its bit length plus the bit length of its address. Use strict evaluation, saving each let-bound value. Store observations in an indexed array, lists as linked records and recursive continuations on a stack. Pass references to whole tables and arrays. Allocate sequentially within a round and reuse the arena on the next round. Even retaining all allocations for a round uses polynomial space by the loop counts and record sizes below, so addresses have $O(\log z)$ bits. The counters also have $O(\log z)$ bits. This model charges copying, following pointers and indexing.

A scalar operation on $W=O(z^2)$ bits costs $O(z^6)$. Schoolbook multiplication and long division take $O(W^2)$ bit operations. Euclid uses $O(W)$ divisions since every two steps at least halve the smaller positive argument. Binary search for an integer square root uses $O(W)$ squarings. Reduce rational results after every operation. Each fixed expression in bounded operands requires at most a constant multiple of their width before reduction. The repeated accumulations need separate bounds below. Thus $O(z^4)$ scalar operations and transfers of individual scalars per unit suffice.

### Input and probes

Read at most $nb$ digits even if rereading the prefixes. On the sample support each prefix integer is at most $2^b$. Build powers of two by shifting and compute the ceiling logarithm by bit length and a power-of-two test. Build the center or a shift in $O(n)$ scalar operations and check spacing by $O(n^2)$ comparisons. For a passing sample, [all queries](../lean/LinearZero/RampQueryCost.lean) lie on a common grid with denominator $D$ of at most $2b+1$ bits. Each intermediate LCM of reduced denominators divides $D$. The grid scale $H=2^{11+\lfloor\log_2 n\rfloor+b}\operatorname{lcm}_i\operatorname{den}(Y_i)$ has $O(z)$ bits. The [integer probe comparisons](../lean/LinearZero/RampTestBits.lean) use a fixed number of products and additions on $O(z^2)$-bit integers. Returning the composition requires at most $n$ counts.

### Records, keys and filtering

Use duplicate-free lists for finite sets. Construct ranges and products by nested loops. For images and unions, test each insertion by a linear scan. Sort the attached edges by insertion using the prescribed lexicographic order. These choices implement the same finite sets and sorted list. A batch of $r$ generated items takes $O((r+1)^2)$ comparisons and copies. One key has at most $n$ interior counts by [key_length](../lean/LinearZero/RampMeterStorage.lean). Each count is at most $n$ since the search starts at a sample rank and can only decrease or stay at zero. Comparing or copying one key takes $O(n+1)$ scalar operations.

Compute endpoint ranks by scanning the input. For each endpoint, each of $864n^2+1$ grid indices and each prefix length through $n$, decode independently. One prefix has at most $n$ steps and each descending search tests at most $n+1$ indices including zero. One trial forms at most $n+1$ points and checks two ranks per point by scanning the input. Including duplicate removal this costs $O((n+1)^2)$ scalar operations per trial. [scan_bits_shared](../lean/LinearZero/RampScanBits.lean) bounds the rational state and trial quantities for **every** index up to the current rank, including the update at the chosen index. The word bound uses the common denominator even though decoding is independent.

For every candidate key, check vertex membership and construct at most $n+1$ midpoints. Each [bounds computation](../lean/LinearZero/RampBoxData.lean) checks at most $n+4$ choices with two rank scans per choice. Endpoints and choices have denominator dividing $D$, and midpoints have denominator dividing $2D$, including the empty-set default. Chain and rank checks leave the cost per key at $O((n+4)^3)$ scalar operations.

### Placement and rejection

Generate at most three proposals per sorted edge. For either anchored job use the [integer bisection](../lean/LinearZero/RampBisectBits.lean) equivalent to rational reconstruction. Even recomputing the search per output width, there are $n$ outputs, $O(z)$ frames per search, $n$ widths per frame and $O(n+1)$ list work per width to retrieve counts. The free job uses one frame. [local_price](../lean/LinearZero/RampMeterLocal.lean) bounds the product of these scan and job allowances with the cubed arithmetic word by $20\cdot300^3 z^{10}$, using the actual anchored trace length.

The same file proves `anchored_suffix` and `free_suffix`. Every suffix sum is an integer of $O(z^2)$ bits divided by $4096n^2 2^b$. This controls the unreduced subtraction from the right endpoint too. Recomputing suffixes from the list takes $O(n^2)$ additions and visits. Projection uses the same bounds computation as above per cut, followed by clipping and flooring. [raw_stored](../lean/LinearZero/RampMeterStorage.lean) bounds even rejected arcs by $n+2$ knots with tick at most $H$ and count at most $n$. Checking legality by rank scans costs $O((n+2)^2)$ scalar operations per arc.

### Paths

Keep each previous layer while constructing the next. A predecessor inspection evaluates at most two full rows. [path_word](../lean/LinearZero/RampExpectedPath.lean) gives at most $2n+1$ knots and bounds the comparison products. More explicitly, each [loss term](../lean/LinearZero/RampLossBits.lean) uses $O(z)$ bits, with denominator $n^2 H$ times a positive tick difference. A partial denominator multiplies at most $n$ such factors, and the numerator sums at most $n$ products of the same order. This gives $O(nz+\log(n+1))$ bits even before cancellation. Evaluating, copying or extracting counts from one row takes $O(n+1)$ scalar operations.

Together these implementations use at most a uniform constant times the metered charge on each reached round. Summing through first success and applying the Lean expectation bound gives the claimed bit complexity.

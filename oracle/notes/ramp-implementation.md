# Expected bit complexity of the ramp implementation

For $n>0$ independent observations from a common density on $[0,1]$ bounded almost everywhere by $M$, choose $J=\lceil\log_2(2nM)\rceil$. With binary prefix access, the ramp algorithm returns the exact occupied composition almost surely. Its length gives both $m^-$ and $m^+$. The expected number of bit operations in the model below is

$$O\big((n+1)^{12}(n+1+J)^{10}(1+J)\big).$$

For fixed $M$ this gives $O(n^{22}\log(2n))$. The exponent allows independent decoding, quadratic sorting and exhaustive predecessor searches. It is a conservative upper bound. The algorithm does not need $M$ or $J$. It need not terminate on a tie between compositions. Exact real cut locations and worst-case exact decisions are separate problems.

**Proof boundary.** [Lean proves the expected arithmetic bit bound](../lean/LinearZero/RampCodeWidthExpected.lean) for the [complete sequence of instructions](../lean/LinearZero/RampCodeRetry.lean) through first acceptance. It gives an explicit inequality in $n$ and $J$. The growth rates above follow by simplifying that inequality. The memory and control estimates below are paper arguments. The theorem excludes compiled Lean runtime costs and the separate Python screening optimizations.

## What Lean counts

Write $b=58+\lceil\log_2(n^{26})\rceil+j$ at round $j$, and $z=n+3b+2$. A local unit has normalized price $z^{10}$. Each routine returns its value and a natural number. The following bounds hold before taking expectations.

* [Graph construction](../lean/LinearZero/RampMeterGraph.lean) uses $(r+1)^2$ units for batches of size $r$ requiring duplicate removal or sorting. It counts the product before removing duplicate keys, checks all keys, sorts the surviving edges, generates proposals and checks every raw arc. Each of the sizes in `sizes`, increased by one, is at most $B=11000(n+1)^5$.
* [Path search](../lean/LinearZero/RampMeterPath.lean) visits each predecessor list once per arc per layer. It charges skipped entries, recomputing losses, copying selected rows and the terminal scan. For $f$ legal arcs, `finish_spec` bounds this by $7(n+1)(f+1)^2$ units.
* [A round](../lean/LinearZero/RampMeterRound.lean) first checks spacing. On success it calls the solver once at the center and twice per coordinate. Each query costs at most $L=16(n+1)B^2$ units. The round costs at most $R=n+2+(2n+1)L$ units, including the probes and final answer. An early spacing failure costs one unit. `attempt_eq` proves equality with the original round, including the ordering used to resolve equal losses.
* [The stopped sum](../lean/LinearZero/RampMeterExpected.lean) charges the units actually returned times $z^{10}$. `stops` includes the first passing round. `measurable_total` and `expected_total` apply to this input-dependent sum. With $A=n+b_0+2$ and $K=\sum_{i\ge0}(i+1)^{10}2^{-i}$, its expectation is at most
  $$3^{10}R\big[A^{10}+(A+1+J)^{10}(J+K)\big].$$
  Indeed $z\le3(A+j)$ and the probability of reaching round $j+1$ is at most $\min(1,2nM\,2^{-j})$ by the [gap argument](ramp-gap.md). Summing uses no independence between rounds.

## Which bit operations are verified?

The [serial kernels](../lean/LinearZero/RampSerial.lean) use lists of bits, least significant first, with implicit high zeros. The width $w$ is a public loop bound. The data cost counts Boolean gates, bit tests and single-bit list reads, tails and cons operations. For example, each ripple column uses two reads, two tails, seven gates and one cons. The counter is explicit in the definitions. Lean checks its bound and the numerical result together. It does not infer the cost from machine code. The natural number interpretation `val` is used in the specifications. Boundary encoding (`pack`), loop control, counters, allocation and address costs are separate.

For operands below $2^w$, $w\ge1$, the following bounds hold in this model.

| Computation | Bit-data operations |
|---|---:|
| Ripple with carry or borrow | $12w$ |
| Full product | $\le w(24w+4)$ |
| Quotient and remainder for positive divisor | $w(12(w+1)+6)$ |
| Square root of a $2w$-bit radicand | $\le60w^3$ |
| $\lfloor\sqrt{a/b}\rfloor$ for positive $b$ | $\le90w^3$ |
| GCD, including zero arguments | $\le110w^3$ |

[Root extraction](../lean/LinearZero/RampSerialRoots.lean) removes two bits recursively. If the shorter root is $a$, the next bit is decided by subtracting $(2a+1)^2$ and inspecting the borrow. Euclid performs two steps per iteration. Unless the second register becomes zero it more than halves. These algorithms implement the cubic allowances without assuming an integer square root or GCD instruction.

**General trace theorem.** [Op.spec and replay_spec](../lean/LinearZero/RampSerialOps.lean) cover copy, addition, truncated subtraction, comparison, multiplication, division, remainder, GCD and quotient square root. If a round returns $u$ local units, a trace of at most $uCz^4$ such requests on $Kz^2$-bit inputs costs at most $110CK^3uz^{10}$ bit-data operations for $K\ge1$. [convert and expected_bits](../lean/LinearZero/RampSerialExpected.lean) prove the deterministic and stopped bounds. The latter assumes `conforms` on reached rounds, including positive divisors. The trace supplies the operands. This theorem alone does not construct the solver's trace or check dependencies between successive requests.

**Concrete applications without a trace hypothesis.**

* [trial_root and expected_scan](../lean/LinearZero/RampSerialScan.lean) start from the reduced rational radicand. They cover flooring and square root at every possible trial of each independent prefix, with a second evaluation allowed for the update. Forming the rational radicand is outside this count.
* [tick_spec, anchored_width and free_tick](../lean/LinearZero/RampSerialTicks.lean) start from encoded scale, mass, offset, sample size and bracket data. They form both operands, divide and extract the root, feeding intermediate bit lists directly to the next operation. The result agrees with the rational width after division by the output scale. Each tick costs at most $255w^3$ bit-data operations. [expected_ticks](../lean/LinearZero/RampSerialTotal.lean) sums these costs over all visited frames plus output, both anchored searches and the free evaluation for every edge. This schedule computes a vector once per frame and allows unused proposals.

Both expectations include the center and both shifts at every coordinate of every spaced round through first success. They count the specified arithmetic within those queries. The complete program below uses rational bisection directly. Its instruction count differs from that of the specialized integer reconstruction routine.

## From prefixes to the complete arithmetic trace

The [program interpreter](../lean/LinearZero/RampCodeCore.lean) runs a continuation on each computed answer. For example, the borrow from a comparison can determine the endpoints of the next bisection. The `fast` backend evaluates requests with native arithmetic. The `serial` backend packs the operands into bit lists, executes the verified operation and decodes the result. Each division instruction carries a proof of a positive divisor. Lean proves that the two backends produce the same value and the same ordered trace, including the calls selected by data-dependent branches.

| Stage | Verified program |
|---|---|
| Signed and rational arithmetic | [Products, comparisons, GCD normalization, exact division and rounding](../lean/LinearZero/RampCodeRat.lean) |
| Graph | [Ranks and list operations](../lean/LinearZero/RampCodeLoops.lean), [prefix decoding](../lean/LinearZero/RampCodeScan.lean), [midpoint validity](../lean/LinearZero/RampCodeBounds.lean), [key deduplication and insertion ordering](../lean/LinearZero/RampCodeEdges.lean) |
| Proposals | [Run data and bisection](../lean/LinearZero/RampCodeSearch.lean), [grid scaling, suffix sums, projection and free starts](../lean/LinearZero/RampCodePlace.lean) |
| Decision | [Integer losses, path comparisons and count extraction](../lean/LinearZero/RampCodePath.lean), [spacing, legality, center and both shifts](../lean/LinearZero/RampCodeRound.lean) |

[serial_round](../lean/LinearZero/RampCodeRound.lean) gives equality to `GridPath.round` for every positive sample size, round index and input vector. [retry_stop and exact_sequence](../lean/LinearZero/RampCodeRetry.lean) show that the trace with sufficient fuel is the concatenation of the traces from round zero through the first success, in order. Extra fuel leaves that sequence unchanged. Almost surely every optimum has the returned composition and its length gives both extreme counts under the sampling assumptions above.

Arithmetic instructions operate on magnitudes. Sign bits, Boolean logic, public loop bounds derived from $n,j$, input encoding, list traversal, indexing, allocation and branch dispatch use the host language. For instance, the comparison selecting a branch issues arithmetic instructions and the host chooses which continuation to run. The trace is an executable record of arithmetic requests on this input. Replaying it evaluates the recorded operands. The original program establishes the dependencies and chooses the requests.

**Uniform bounds for the generated trace.** Write $N$ for `Tape.count` and $W$ for `Tape.width`, the largest input magnitude bit length plus one, with minimum one. [instructions_spec](../lean/LinearZero/RampCodeRetry.lean) bounds the arithmetic cost by $110NW^3$ for both per-call widths and fixed-width replay. [arithmetic_stop](../lean/LinearZero/RampCodeCost.lean) identifies the stopped sum with the cost of the actual concatenated trace. Neither result assumes a supplied trace or a bound on its shape.

[instruction_bound](../lean/LinearZero/RampCodeCountRound.lean) proves $N\le 1000 R z^4$ for **every** natural input vector. This counts the executed arithmetic calls, including failed rank trials, duplicate removal, sorting, checks on rejected arcs and both losses in a row comparison. At a bisection step the proof charges only the selected recursive branch. The proof first derives an explicit polynomial in $n$ and $b_j$, then compares its coefficients with the expanded bound. The constant 1000 is a sufficient upper bound.

[width_bound](../lean/LinearZero/RampCodeWidthExpected.lean) proves $W\le 10{,}000{,}001 z^2$ whenever $w_i<2^{b_j}$ for all $i$. The proof tracks the actual operands of each arithmetic instruction, including temporary products before rational reduction. The constants are deliberately loose. Four parts of the argument explain why repeated operations fit.

* [Rank search](../lean/LinearZero/RampCodeWidthDecode.lean) uses the existing invariant for visited scan states. It applies even when every trial fails.
* [Bisection](../lean/LinearZero/RampCodeWidthBisect.lean) follows the selected branch and bounds its endpoints from the visited intervals. [Partial sums](../lean/LinearZero/RampCodeWidthSum.lean) contain at most $n$ widths of linear bit length.
* [Cut placement](../lean/LinearZero/RampCodeWidthPlace.lean) bounds the suffix sum, projection and grid conversion. [Feasibility checks](../lean/LinearZero/RampCodeWidthLegal.lean) cover all proposed arcs before filtering.
* [Path search](../lean/LinearZero/RampCodeWidthPath.lean) uses the bounds for unreduced losses on valid paths, including the cross products in comparisons. The [outer round](../lean/LinearZero/RampCodeWidthRound.lean) checks spacing before running the center and shifted queries.

[budget and expected_ramp_arithmetic](../lean/LinearZero/RampCodeWidthExpected.lean) discharge both cost hypotheses of [expected_arithmetic](../lean/LinearZero/RampCodeCost.lean). Multiplying $110NW^3$ out gives a per-round bound of $110\cdot1000\cdot10{,}000{,}001^3 R z^{10}$. The rejection tail controls the sum of those prices through acceptance, with no additional trace assumptions.

**Executable example.** For $n=1$ and $X_1=2^{-29}$ the prefix at round $j$ is $2^{29+j}$. Spacing rejects the first round. The second returns `[1]`. The [regression check](../lean/LinearZeroRun.lean) gives the loop fuel for three rounds and checks the two-round trace, with 2,080,426 arithmetic requests and $W=435$. The test uses `fast` for the long trace and checks `serial` separately on small computations. This count reflects the intentionally exhaustive scan, including repeated decoding of prefixes.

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

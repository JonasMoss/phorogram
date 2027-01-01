# Referee report on fine-grid excess risk

I reviewed [the upper bound](../notes/grid-excess-upper.md), including §6, and [the lower bound](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/grid-excess-lower.md) at 209bca1 as an independent AI referee. **I found no gap affecting either theorem.** I recommend one clarification to the local lemma below.

For a fixed nonuniform $H^1$ density and all sufficiently large $n$, the two arguments give order $1/G$ for the equal grid and for the infimum of expected excess over deterministic menus of size at most $G+1$, uniformly for $G\ge n$. The upper argument also covers deterministic $d$-fine menus for $0<d\le1/n$. I see no justification here for extending that last quantifier to menus chosen from the sample. These are paper proofs. The iterated quantifiers in [menu_lower](../lean/MenuLower/Main.lean) do not imply this regime. This addresses the order question in [issue 5, item 2](https://github.com/JonasMoss/phorogram/issues/5), leaving the asymptotic constant open.

## Endpoint convention in upper §1

For (1), explicitly assume neither sample hits the block endpoints, or count the observations in $(l,r]$ and require agreement on its complement. All applications already avoid endpoint hits almost surely, including the countably many bisections in §6.

For a general closed block without this convention, take $f(x)=2-2x$, the common menu $\{0,0.4,0.5,1\}$, $B=[0.4,0.5]$, and samples $(0.4,0.9)$ and $(0.45,0.9)$. Both have one point in the closed block. There is no interior knot, so $F=0$. In order of using neither cut, only the left cut, only the right cut, or both cuts, the first losses are $1/3,7/40,1/3,43/120$ and the second are $1/3,9/5,1/3,41/15$. The best loss increases. This illustrates why the initial null-event convention matters when extracting the lemma.

## Upper proof

* Deletion controls residual jumps for every minimizer. Pooling preserves the ranges of means and residuals. When both exterior widths exceed $Ab/F$, the new position of the shared cut lies strictly inside the pooled pair. Substitution gives (2) including the mixed term. Both remainders are $O(b^2/w)$ and opposite mass and width changes give the needed factor $F$ in the sum of linear terms.
* In the motion step the derivative per unit displacement is the difference of the two values of $H(2\mu-H-2f(k))$. Its absolute value is $O(\phi)$. Finite minima suffice even at ties, and compact intervals short of time one avoid vanishing widths. All collapsed bins are empty. Conditional on the sample, differentiating the finite polynomial in the retention probabilities gives exactly the stated integral. Positive loss difference forces use of the available knot in every optimum.
* The first acceptable radii exist even at the domain edges. In §6, a bin of width $w\ge 1/(Kn)$ contains at least $w/\delta$ cells, so the first radius fits. At the last fitting index $w<3r_i\le9a_i$. The height bound therefore implies the count condition. The chosen initial gaps have ratio at most three since $1/J\ge2d$. Bisection preserves the ratio and parity needed for the exchange.
* For regular triples, write $t=m+1\ge2$. The threshold gap divided by $100K/t^2$ is
  $$
  \frac{t}{t-1}-\frac{1+1/t}{10(1-1/(10t^2))}>\frac12 .
  $$
  After fixing a designated observation in each cell, only one of them counts on the failing side. In both grid constructions $Kna_{m-1}\ge3^{m-1}/30$ with $a_i=r_i$ on the equal grid. Bernstein therefore gives the claimed exponent after absorbing finitely many small levels. On the selected count bounds the probability of any point in the resampled left cell is at most $0.02/0.9$, sufficient for the exchange.
* The event $E=E_{kij}$ stays inside the conditional expectation. Given $\mathcal D$, the resampled copy is independent of the original and uses the ordinary random menu. With $U$ denoting its unflagged event, the two comparisons give
  $$
  \Pr(U\mid\mathcal D)\,\mathbb E[1_E\Delta_k\mid\mathcal D]
  \le C R\,\Pr(E\mid\mathcal D)\,\mathbb E[F_{kij}(Z)\mid\mathcal D].
  $$
  Outside the selected count bounds the left expectation is zero. The even endpoints keep all exterior flags unchanged. Removing the conditioning restores the same joint law of sample and marks for every fixed triple. This permits overlap counting with a single ordinary optimizer. Conditioning on the first acceptable indices during resampling could invalidate this step.
* On irregular blocks the designated pair costs at most $(n\delta y)^2$. All remaining points are fresh iid draws in this unconditional estimate. The previous failure gives the exponential tail. Summing $y^2\le M\eta_m^{-1}\int_B|f'|$ also covers $y=0$. The common factor $R(n\delta)^2R/\delta$ is $O(\delta 9^m)$. Multiplication by $(m+1)^2(2m+1)$ still leaves a summable series against $d_m$. Right approximation, domination by the one-bin loss and the invocation of [Theorem 1](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/many-knots-rate.md) at $d=1/n$ all have the requisite hypotheses.

As a finite check I enumerated all 1,716 count vectors of six observations on eight cells, with all 16 retention masks, for $f(x)=2x$. Widths were equal or proportional to $(1,1,2,2,3,3,1,1)$. For each flagged knot of positive loss difference I tried all even block endpoints inside or at its adjoining bins and all unflagged redistributions preserving both side counts. Exact integer scaling of the partition costs gave 26,176 and 111,552 comparisons respectively. In every case the ordinary resampled optimum cost at most the original available optimum and used some interior block knot. This checks the direction and feasibility of the exchange only.

## Lower proof

* The added mesh has $O_f(n)$ points. Discarding gaps leaves total length at least $h/4$ independently of the menu. Cauchy–Schwarz gives (2). Separation uses the same vertical and horizontal units at all centres. The long-bin argument works also across the boundary of $[-H,H]$ because the two middle pieces alone save order $H^3$ and the domain has length $2H/h$.
* I recomputed the leading sum in (4) as $0.247607967$. Minimizing $(x^3+1)/12+a/(x+b)-0.0007$ gives $0.115648918$ and $0.137148148$ for the two stated pairs. The first expression is increasing from $0.8$ onward and exceeds $0.1475$ there. The replacement's denominator correction coefficient is at most $(0.2+\zeta)^2/((1-2\varsigma)(1-\varsigma))<0.04013$, and $0.1/1.9>0.052$. This step has no fixed error that could overwhelm a tiny $r/j$.
* Even for $r/j^2\to0$, the left compensator through $j^2$ and the single right jump give $j/2\le y_0\le2j$ on both sides. Only the initial right event costs order $r/j^2$. For the stopped exponential, $e^x-1\le2x$ on $[0,1]$ gives the stated positive-height probability. The quadratic generator and overshoot bound yield $\mathbb EU\le10h_1y_0$. Subtracting the time tail leaves $y_0/(4h_1)$ on each side. The tube after stopping has a fixed positive radius, and the subsequence argument gives a positive lower bound uniformly in starting data.
* On the block event the discrepancy in the count is $O(1/j)=O_f(n^{1/3})$. The Poisson likelihood ratio is uniformly bounded below there. Conditional on the block, Lemma 0 with moment two applies to the remaining atomless law, and the dyadic failure probabilities sum to $O(M/(\varphi\Lambda))$. Both comparisons are multiplicative. The resulting probability is at least a constant times $r$ with no menu-dependent lower cutoff. Disjoint replacements and $nj\rho^2=1/|\beta|$ finish the claimed rate.

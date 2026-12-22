# Prior work on optimal irregular histograms

This review concerns the pre-sample MISE problem. The [separate literature check on occupied bin counts](../../literature/irregular-count/README.md) covers minimization of realized squared error over partitions.

## Verdict

Credit the unrestricted sharp MISE oracle and locally equal subdivisions to
Atsuyuki Kogure. There is also a prior data-driven procedure with the same
global target. Our strongest candidate contribution is a direct local
plug-in construction with an actual full-sample MISE proof. The deterministic
$H^1$ result is a possible regularity extension. Priority for these
refinements is unresolved.

## The decisive sources

* [Kogure (1987), Annals of Statistics 15, 1023–1030](https://doi.org/10.1214/aos/1176350490).
  The [full text](../../literature/kogure-1987-optimal-cells.pdf#page=2)
  gives the infimum over all partitions in Theorem 1 (p. 1024) and
  asymptotic attainment by locally equal cells in Proposition 2 (p. 1025).
  Theorem 1 assumes twice continuous differentiability and square
  integrability of the density and its first two derivatives (C.1–C.2).
* [Kogure (1989), ヒストグラムのための最適な級区間：MISE基準](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf)
  is the author's own exposition in Japanese. This is the primary source
  for the formulas below. The scanned equations on pp. 238–239 and
  242–244 were checked directly. Theorems 3 and 4 cite [11], the 1987
  paper. Theorem 5 cites [10], the 1986 Yale dissertation. I did not
  inspect the dissertation itself. The author's [publication list](https://k-ris.keio.ac.jp/html/100012466_ronbn_ja.html)
  also lists *Data-Based Cell Selection Rules for a Histogram*, Sugaku
  Expositions 4 (1991), 111–121. I have not verified the English text.

### The oracle

[Theorem 3, pp. 242–243](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf#page=7)
uses the ordinary histogram with expected squared integrated error.
Equation (5.1) gives the usual multinomial variance plus projection bias.
For a nonconstant density the displayed oracle is
$$
\inf_{P}R_n(P)\sim \frac{3}{2\,6^{1/3}}n^{-2/3}
\int |f f'|^{2/3}.
$$
This is exactly the constant in [our deterministic proof](optimal-placement.md).
It includes optimization of cell count. The corresponding leading risk
relative to optimal regular bins is $\int |ff'|^{2/3}/(\int f'^2)^{1/3}$,
also displayed by Kogure. This explains why some targets offer little
room for improvement even with perfect placement.

The exposition assumes absolute continuity of $f,f'$, square
integrability through the second derivative, and $\int f'^2>0$
([A1–A3](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf#page=2),
[A4](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf#page=3)).
On a bounded interval these are $H^2$ assumptions plus nonconstancy.
They impose no positive lower bound. Our $H^1$ theorem weakens that
exposition. For instance the normalized density proportional to
$1+|x-1/2|$ belongs to $H^1$ but not $H^2$. The class of grids in an
optimality statement also matters. The 1987 lower bound covers all
partitions. A risk expansion along prescribed designs alone cannot
give that lower bound.

For the spatial shape, minimizing the local leading loss
$f'^2/(12q^2)+fq$ gives $q^3=f'^2/(6f)$ where $ff'\ne0$.
In [Kogure (1987), p. 1028](../../literature/kogure-1987-optimal-cells.pdf#page=6),
the minimizer following (3.13) is exactly $t_i^*=w_n n^{1/3}q(x_i)$,
where $w_n$ is the coarse cell width. This is a population calculation.
The reciprocal width rule is also attributed to Kogure and Scott in
[Mohlin, equation (15)](https://lucris.lub.lu.se/ws/portalfiles/portal/194854013/WP18_12.pdf#page=14).
Writing it in terms of $(\sqrt f)'$ is an algebraic identity. Do not
claim priority for either the local proportionality or its substitution
into the risk. At zeros and flat regions our clipped approximation
argument is a separate technical detail.

### The data-driven result

[Section 6, pp. 243–244](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf#page=8)
defines POLEC (partitions of locally equisized cells). Divide the domain
into equal blocks of width $w$ and split each block $i$ into $k_i$
equal cells. Theorem 4 shows this restriction preserves the sharp
benchmark. This is also the geometry of our initial split-sample
construction. Our later quantile grid may cross pilot boundaries.

Rule 5 chooses subdivisions by minimizing an unbiased estimate of
fixed-grid MISE up to a common term. In our notation, with empirical
proportions $\hat p_i,\hat p_{ij}(k)$, the per-block score may be written
$$
k\left[2\hat p_i-(n+1)\sum_{j=1}^k \hat p_{ij}(k)^2\right].
$$
This follows from the displayed unbiased score above Rule 5. Positive
common factors do not change the minimizer. Equivalently one can use
counts and replace the bracket by $2nN_i-(n+1)\sum_j N_{ij}^2$.
For implementation take care with empty blocks, bounds and ties.
The rule uses the empirical counts directly and does not require an
independent pilot. Theorem 5 is on a finite interval and restricts the
block width and the subdivision cap. Use the scan for its precise
exponents and the author's double-inequality notation.

**What the ratio says.** Kogure's displayed Theorem 5 states almost sure
convergence of $R_n(\widehat P)/\inf_P R_n(P)$ to one, where the
deterministic risk function is evaluated at the data-selected grid.
The distinction from $\mathbb E\|\hat f_{\widehat P}-f\|_2^2$ is made
explicitly in the author's discussion of the regular case on
[p. 242](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf#page=6).
These two claims need different arguments. Do not infer that the
thesis lacks a stronger result from the displayed theorem alone.
Our [sampling-error theorem](uniform-sampling.md) addresses the
gap for a class of selectors. It does not by itself establish expectation
convergence of a random risk ratio without tail control.

## Plug-in and adjacent approaches

| Source | What overlaps and what differs |
|---|---|
| [Scott (1979)](https://doi.org/10.1093/biomet/66.3.605) and [Wand (1997), section 3](https://matt-p-wand.net/publicns/Wand97.pdf) | Optimal common width and plug-in estimation of a global roughness functional. The local intensity function is the distinction. |
| [Stone (1984)](https://digicoll.lib.berkeley.edu/record/85658/files/34.pdf) | Data-based regular-grid selection with asymptotic integrated squared loss optimality. Read alongside Kogure for the jump from one common resolution to local choices. |
| [Kanazawa (1988)](https://kenkyu.kanagawa-u.ac.jp/kuhp/KgApp?detlId=22&detlSeq=32&detlUid=ymkigigeggy) and [author's 1993 account of the spacing method](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0842-08.pdf) | Estimates cutpoints by a spacing criterion for a Hellinger approximation target. See pp. 146–147 for constraints on neighboring cell sizes and the difficulty of uniform control with random cutpoints. |
| [Huesemann and Terrell (1991)](https://www.sciencedirect.com/science/article/pii/0047259X9190113G) | Bivariate optimization. The abstract credits Terrell and Scott with earlier univariate variable-interval work. [Scott's CV, item 145](https://www.stat.rice.edu/~scottdw/cv.pdf) lists a 1983 working paper on variable windows. The identity and contents of the underlying item remain unconfirmed. |
| [Rozenholc, Mildenberger and Gather (2010)](https://www.sciencedirect.com/science/article/pii/S0167947310001660) | Penalized likelihood selection between regular and irregular grids. Useful comparator. |
| [Yu, Pasupathy and Chen, section 3](https://web.ics.purdue.edu/~pasupath/PAPERS/2021yupasche.pdf) | Poisson-rate estimation with a derivative plug-in based on coarser counts for a global width. Particularly close pilot ingredient in a different experiment. |
| [Variable bin size selection for PSTHs](https://pmc.ncbi.nlm.nih.gov/articles/PMC4697651/) | Variable-bin Poisson squared-error criterion. Expanding its square leaves a grid-dependent term proportional to $\sum_i(2N_i-N_i^2)/w_i$, the same algebra as our alternative risk score for fixed totals. |

The search did not locate a source combining the following steps in
the iid problem: estimate the local square-root slope with nested
histogram counts, correct its squared noise, stabilize the resulting
intensity, invert the cumulative intensity and prove sharp ordinary
MISE with full sample reuse. This is a negative search result only.
A simpler plug-in might already exist without the two-resolution refinements.

## Search trail and research decisions

Searches included irregular, unequal, variable-cell, variable-interval
and locally adaptive histograms, locally equisized cells and POLEC,
derivative and pilot plug-ins, spacing methods, local bin widths for
Poisson processes, and Japanese-language searches for Kogure's work.
The [OpenAlex citing-work query](https://api.openalex.org/works?filter=cites:W1964085646&per_page=100)
returned [33 records](../../literature/kogure-citations.csv) despite the paper record
reporting 37 citations. These are titles and bibliographic leads,
including duplicate versions, not 33 verified full-text readings.
An arXiv full-text tool query returned no usable response.
Coverage of dissertations, books and older reports is incomplete.

1. Use **Kogure's oracle** as the benchmark. Introduce our method as a
   direct plug-in aimed at attaining it.
2. Compare against Rule 5 with a documented tuning convention. Distinguish
   any practical implementation from the asymptotic existence statement.
   The existing BR comparison answers a different question.
3. State the assumptions and risk target explicitly. Leave priority
   for same-sample efficiency open.
4. Keep the elementary split pilot, its Lean result, and the more
   elaborate practical procedure distinct. A comparison with a single
   basic derivative pilot would help identify what the refinements buy.
5. Audit the uniform sampling theorem separately against empirical
   process and histogram model-selection results before claiming priority.

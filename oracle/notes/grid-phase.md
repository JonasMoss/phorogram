# Does the optimizer get to choose the phase?

**Paper argument, no Lean proof.** Two independent AI referees
([A](../reviews/grid-phase-a.md), [B](../reviews/grid-phase-b.md))
accepted Claim 1 and accepted Claim 2 conditional on the cited paper
inputs. Their corrections are incorporated below. This extends the
[return problem](poisson-transition.md). Part I works entirely inside
that problem. Part II proposes a transfer to the actual *linear oracle*
using the paper results in [MC](mean-constant.md) and [BL](borel-law.md).
Both reviewers checked the repairs in their [follow-up](../reviews/renewal-fifth-a.md)
[reports](../reviews/renewal-fifth-b.md). No pilot result is
claimed. All counts below are the **least** occupied counts.

## I. Fixed endpoints in the return problem

Fix $z>0$. Use iid Borel gaps $K_r$, ranks $T_j=\sum_{r\le j}K_r$,
$T=T_M$. A path selects a subset of these renewal ranks including $T_0=0$ and $T_M$. An edge from $i$ to
$j$ has $k=j-i$ and integer displacement $m$. Its cost is
$$
z^2k^3/12+(m-Uk+zk(i+j)/2)^2/k .
$$
Let $D_M(A)$ minimize the edge count among optimal paths with
$\sum m=A\in\mathbb Z$. The phase $U$ disappears from this optimization.
Indeed, up to terms common to all paths the objective is
$$
\sum\left[m^2/k+z(i+j)m-2Um\right].                    \tag{1}
$$
In the free problem $\sum m$ is unrestricted. Its uniform-phase mean
count per gap is $q(z)$ of the return note.

**Claim 1.** For every fixed irrational $z$, almost surely
$$
\lim_{M\to\infty}\sup_{A\in\mathbb Z}
|D_M(A)/M-q(z)|=0 .
$$
The same holds for the free count uniformly over its initial phase.
In particular an endpoint chosen after seeing the entire path is allowed.
This is a pointwise result in $z$, with no rate as $z$ tends to zero.

### 1. Forced gaps and uniform averaging

A gap $K>1/z$ forces both endpoints, even with prescribed total
displacement. Inserting the missing endpoint costs strictly less by
the split test in the return note and keeps the total unchanged.
Group gaps into cycles ending in the first such large gap. The preceding
short run can be empty. Its starting rank is $S$, and its phase is
$V=U-zS$ modulo one. Adding an integer to $V$ merely shifts each
increment by that integer times $k$. The forced gap itself always
contributes one edge.

Here is the averaging argument in detail. For any fixed short word $w$
of gaps preceding the large one, the empirical measure of $-zS$ at
cycle starts marked by $w$, per cycle, tends to
$\Pr(w)\,dV$ on the circle. For nonzero integer $h$ the multiplier
$\exp(-2\pi ihzL)$ across a cycle of rank length $L$ has mean $r$ with
$|r|<1$ since $L$ has consecutive integers in its support. The unmarked
Fourier sum through $N$ cycles has second moment $O_h(N)$ by the
geometric series. Use Borel–Cantelli along squares and bounded increments
between squares. Marking subtracts a bounded martingale difference
after removing the mean mark, since the current word is independent of
past cycles. This proves the assertion simultaneously for all words
and frequencies. Interval discrepancy tends to zero by a finite mesh,
hence uniformly over all rotations $U$, even sample-dependent ones.

For a fixed word the free reward is piecewise constant in $V$, with
finitely many exceptional points. Each possible edge rounds its ideal
increment to a nearest integer. On $0\le V\le1$ this leaves finitely
many paths, whose relative costs are affine in $V$ by (1). Ties between
different totals occur at only finitely many phases. Ties with the same
total may persist, and are settled by the minimum count. Apply the
marked averaging argument first to finitely many words. Discarded
cycles cost at most their number of gaps, integrable since cycle sizes
are geometric. The strong law and then removal of the truncation prove
the free assertion. The longest incomplete run is $O_z(\log M)$ almost
surely by a geometric tail bound.

### 2. How to impose the endpoint

For the given $A$ take $U=A/T+zT/2$, reducing modulo one with the
corresponding change of $A$ if desired. The ideal increments sum to
$A$ for *every* partition. The freely rounded solution therefore
misses the endpoint by an integer $|d|\le M/2$. Put this entire error on
the largest gap $K_{\max}$, a forced edge eventually. The excess over
the free minimum is at most
$$
(d^2+|d|)/K_{\max}=o(M).
$$
Indeed $\Pr(K_{\max}\le CM)\le\exp(-c_C\sqrt M)$ by the Borel tail,
so $K_{\max}/M\to\infty$ almost surely. This bound is uniform in $A$.
It needs neither a small phase error nor independence of the tilt.

The excess of the constrained solution is the sum of nonnegative
excesses over the short runs and forced edges. On a fixed finite list
of words remove small intervals about all phase ties of distinct totals.
On the remainder, choosing a nonoptimal total costs at least a fixed
positive amount. This follows by compactness, since for bounded cost
there are only finitely many increments in local coordinates.
So only $o(M)$ such runs can choose a wrong total. With the correct
total the run must minimize cost and then count at that total by local
replacement. It gives exactly the free least count, even at persistent
ties. Uniform phase averaging bounds the removed fraction by the
lengths of the deleted intervals times bounded word sizes. Let these
lengths vanish and remove word truncation. This proves Claim 1.

The argument also works between the first and last forcing gaps
inside a prefix, discarding the two boundary runs. The maximum gap
on this interior still dominates $M$ almost surely, by the same bound
on the middle half of the prefix. This version is used below.

### 3. A rational obstruction

For $z=p/b$ in lowest terms, use the same Fourier argument on the
finite cyclic group. A fixed phase explores just its translates by
$j/b$, $0\le j<b$. Even uniformity over the **initial** phase fails in
general. At $z=2/3$ put $p_1=e^{-1}$. Only two consecutive unit gaps
can merge. Starting at rank $i$, they may merge exactly when
$$
\{U-(2/3)(i+1/2)\}\in[1/6,1/2].
$$
This includes both endpoints because either nearest integer may be
chosen at a tie. Generically one residue class qualifies, so the
limiting retained fraction is $1-p_1^2/3=0.954888\ldots$.
At $U=1/6$ two consecutive classes qualify. Along triples of unit
gaps the two possible merges overlap. There cannot be three consecutive
eligible starts. Thus the savings per gap are $(2p_1^2-p_1^3)/3$ by
counting eligible starts minus overlapping pairs, and the retained
fraction is $0.926372\ldots$. These frequency statements follow from
uniform residues at renewal starts with iid future gaps, using the
same Fourier argument (split into disjoint triples for the marks).
Take $A$ from each free optimum to witness the failure also for
uniformity over constrained endpoints. This does not contradict the
uniform-phase integral, which gives zero mass to the special phases.

**Which phase is actually uniform?**

The circle law holds at cycle starts before optimizing the local word.
A phase observed at a *selected* knot can have selection bias. Also,
the proof with a fixed irrational $z$ does not establish uniformity over nearby
rational approximants as the word length grows. Part II uses fixed
finite words first to avoid needing such a bound.

## II. A proposed transfer for linear densities

Let $f(x)=1+s(x-1/2)$ on $[0,1]$, $0<s<2$, and $G/n^2\to d\in(0,\infty)$
deterministically. Put $z(x)=ds/f(x)^3$. Each rational value is hit at
most once. We need one precaution about ties in the *physical* loss.

### 4. Exact change of variables and the tie convention

Between two grid knots of total width $L$ cells and total count $T$,
assume $L\ge T>0$ and
put $B=\lfloor L/T\rfloor$, $U=L/T-B$. An edge of count $k$ has
width $l=Bk+m$. Up to an additive constant and positive factor the
linear objective is $\sum[k^2/l-\theta k(x_i+x_j)]$ with $x_i,x_j$
grid **indices** and $\theta=ns/G^2$. Use local ranks and indices
starting at zero. Summation by parts gives
$\sum k(x_i+x_j)=2TL-\sum l(i+j)$. Multiply by $B^3$ and drop constants
at fixed ends to obtain exactly
$$
\sum\left[\frac{m^2}{k+m/B}+z_B(i+j)m\right],
\qquad z_B=\theta B^3 .                                  \tag{2}
$$
In a fixed rank window at location $x$ with fitted heights tending to
$f(x)$, $B\sim G/(nf(x))$, so $z_B\to z(x)$.

For a finite word, fixed total and irrational limiting $z$, ties in
(1) necessarily have equal $\sum m^2/k$ and equal $\sum(i+j)m$,
both rational. For these ties compare the coefficients
$$
-\sum m^3/k^2,\quad \sum m^4/k^3,\quad -\sum m^5/k^4,\quad\ldots
$$
lexicographically, finally taking the least count if the rational
functions coincide. Call the resulting free cycle average $q_{\rm lin}(z)$.
This secondary rule is used only among primary optima of equal total.
At phase ties between totals choose any one, irrelevant in the integral.
The rule is invariant under shifting $m\mapsto m+ck$ by an integer
multiple of $k$ because the first unequal moment retains its difference
by the binomial theorem. It is also local under replacement at equal
total. Claim 1 therefore holds with this rule on both sides, by exactly
the same free comparison and replacement proof. The average is measurable
by countable word truncation. Its values at rational $z$ can be assigned
arbitrarily in the spatial integral.

For $z>1/2$ irrational, $q_{\rm lin}=q$. Outside finitely many phase
ties for each word, every allowed merge in the free optimum joins
two unit gaps with identical rounded displacement. Their widths per
observation agree, so every moment agrees. The return note then gives
$q_{\rm lin}=1-e^{-2}(1-z)_+$. Below $1/2$ equality of the two
tie conventions has **not** been assumed.

### 5. Target statement and quoted inputs

**Claim 2 (draft, conditional on the cited paper arguments).** With
$m_G^-$ the minimum occupied count of an exact grid oracle,
$$
\frac{m_G^-}{n^{2/3}}\ \longrightarrow \kappa\int_0^1 (f(x)s)^{1/3}q_{\rm lin}(ds/f(x)^3)\,dx
                                                               \tag{3}
$$
in probability and mean. In particular, for $d\ge (1+s/2)^3/(2s)$
the right side has the explicit factor $1-e^{-2}(1-ds/f(x)^3)_+$.
For $d\ge (1+s/2)^3/s$ the entire leading free count is recovered.
Equality at an isolated threshold has no effect on the integral.
For $f=1/2+x$ the single formula starts at $d=27/16$ and saturation
is predicted from $d=27/8$. This is equality of leading counts only.
It says nothing about equality of losses or of partitions.
The subsequent [return branch](return-branch.md) extends explicit evaluation
to $d=9/8$ and above, with [pilot ratio one](pilot-second.md) throughout.

Here are the precise uses of prior work. Use $y=nF(x)$, $N(y)$ the
number of observations to the left, $P(y)=nA(x)$ the fitted cumulative
count, $u=P-y$, $W=N-y$ and $T_0=n^{1/3}$ in the rest of this proof.
Almost surely no observation is on a grid point or at an interior
integer value of $P$ in an occupied bin, by a finite union over fits.
Adjacent heights of an optimum are nondecreasing by the merge test
for an increasing linear target, strictly so between occupied bins of
a least-count fit. Only an initial empty part is possible.

* The measure of downcrossings $N=P$ between observations in occupied
  bins, divided by $T_0^2$ and located in $x$, tends weakly in probability
  to $\mu(dx)=\kappa(fs)^{1/3}dx$, with uniformly integrable total
  mass. Count shared endpoints once. Indeed the downcrossings alternate
  with the upcrossing jumps counted by $S$ in MC section 2, up to
  bounded endpoint errors on any interval. The possible initial flat
  part is counted at most once. For the local version of MC equation
  (2) in section 7, restrict Theorem 2's comparison to roots inside
  the interval (the same absolute leaf-error sum bounds the restriction).
  The at most two boundary roots are negligible by the last assertion
  of Theorem 2, enclosing them first in fixed intervals of arbitrarily
  small length, and by boundedness of the fixed smoothing kernel.
  In Corollary 7 multiply the one- and two-place tests by interval
  indicators in the uniform place variable. Boundaries have zero mass.
  Proposition 6(ii) covers the grid minimizer. Let the smoothing width
  go to zero as in section 7. No assertion that all downcrossings are
  knots is needed.
* $\int_0^n |u'|^2dy=O_P(T_0)$ by MC section 3, Comparator.
  It gives a common energy bound uniformly integrable after division
  by $T_0$, as required in MC Theorem 2. For general positive linear $f$ the factor
  $2$ in BL is replaced by $1/\inf f$. The tube and block bounds
  BL sections 4–5 are in the transformed uniform sample coordinates.
  They use this energy, not the contact-insertion property for free knots.

### 6. The words seen by a selected crossing

Use BL's blocks of length $b=\lceil\log^8 n\rceil$ in $y$ and
$\delta=1/b$. Blocks with oscillation of $u$ greater than $\delta$
contain $o_P(T_0^2)$ crossings in total by BL (5.1)–(5.2). A good
block containing a crossing lies in the same tube as an active block
in BL (5.3), since $W-u=0$ at a crossing. Thus there are
$J=O_P(T_0^2\sqrt{\log n/b}+1)$ such blocks.

In each of them choose a level $v\in\delta\mathbb Z$ with
$|u-v|\le2\delta$. We need only $|v|\le n+1$. Also discard actual
crossings whose $t_i$ falls outside the block. They lie within
$2\delta$ of its boundary, at most two ranks per block.
Compare integer ranks $0<i<n$ with $t_i=i-v$ in
the block. Discard ranks within $5\delta$ of the block edge or with
an observation within $5\delta$ of $t_i$. The number discarded per
block is $O(1+\log n)$ simultaneously for **all** possible levels
by BL section 6's Poisson window bound (increase its absolute constant).
For every remaining interior rank the unique crossing of $P=i$ lies
within $2\delta$ of $t_i$ by continuity and the level bound. Here
'crossing of $P=i$' means the fitted curve reaches that rank,
whether or not $N=i$. It is an available downcrossing precisely when
$N(t_i)=i$, and its entire $2\delta$ neighborhood is observation-free.
Rank zero and the final rank can be discarded. Hence the available
rank list agrees with the deterministic-level return list except for
$o_P(T_0^2)$ deletions or insertions. Where necessary discard the
single interval between successive returns that straddles each dirty
rank, even if that rank is absent from both lists.

For clarity, the following sampling rule avoids any independence
assumption about the optimizer. Fix an integer $M$. In each good
active block group the **deterministic-level** return gaps in consecutive
disjoint words of $M$ gaps, starting at its first return. Drop the
last incomplete word. Drop every word meeting a discarded rank in
its entire rank span. Also drop boundary words if needed. This costs
$O_P(MJ(1+\log n))=o_P(T_0^2)$ gaps at fixed $M$, including all changes
between the two lists. A word records its left spatial location and
its $M$ spacings. Give each word mass $M/T_0^2$. The empirical measure
converges weakly in probability to
$$
\mu(dx)\,\Pr\{(K_1,\ldots,K_M)\in dw\}.                    \tag{4}
$$
Indeed for any one specified word, at a deterministic level the gaps
after the first return are iid Borel by BL section 7. Apply Hoeffding
to indicators on disjoint groups for all prefix lengths, blocks and
levels, before conditioning the Poisson process on total sample size
(the penalty is $O(\sqrt n)$). The union is polynomial. For a block
with $h$ returns the error in number of groups is at most
$C\sqrt{(h+1)\log n}$ simultaneously, regardless of the random stopping
index. The sum is $O_P(\sqrt{J(T_0^2+J)\log n})=o_P(T_0^2)$ by
Cauchy–Schwarz. The same absolute error works on any fixed spatial
interval, with negligible boundary blocks. Apply the crossing measure
limit above. Finite word truncation and total mass convergence give (4).
This proof takes $n$ to infinity first at fixed $M$.

### 7. Realizing the fixed-end problem within a word

Fix an integer $D$ with $Dds/(2\sup f)^3>2$. Gaps $K>D$ can serve
as the forcing gaps in Part I anywhere in the interval. Increasing
the forcing threshold only groups cycles and does not change their
averaged count. Discard words meeting a crossing in or at a bin of
height above $2\sup f$. This costs $o_P(T_0^2)$ gaps for fixed $M$,
since a bin of height $h>2\sup f$ and count $k$ contributes
at least $kh/4\ge k\sup f/2$ to $n$ times the loss. Thus these bins
carry $O_P(T_0)$ observations in total, each touches at most $k+1$
crossings and each crossing touches at most two words.

Consider an available interior rank in a bin of height $h_0$ with
$r$ observations to its left and $k-r$ to its right within that bin.
Both are positive integers. At the next grid point strictly to its
right the shift is $\eta/G$, $0<\eta\le1$, and there are no intervening
observations on a clean word since the move in $y$ is at most $n\sup f/G=o(\delta)$. The split is feasible for large $n$
since $nh_0/G=o(1)$. BL (2.1) with slope $s$ gives a strict gain if
$$
\eta < \frac{Gs}{n^2 h_0^3}
 (r+nh_0\eta/G)(k-r-nh_0\eta/G).
$$
At either end of an elementary gap $K>D$ one factor before the
perturbation is at least $K$ if the rank was skipped, because any
intervening bin endpoint would itself be a listed return. The other is
at least one. Thus these endpoints are actual grid knots. Keep the
part from the left endpoint of the first forcing gap to the right
endpoint of the last, dropping the word if none exists. The trimmed
fraction tends to zero as $M\to\infty$ in the limiting word law,
since the two end runs have geometric tails. Every occupied-bin
endpoint is a crossing, so charge each occupied bin to its right endpoint. Count ranks
on left-open, right-closed spans. Each omitted crossing gap carries
at most one charge, with no duplication at shared endpoints.

Fix a retained finite word and let its location tend to $x$. Its
trimmed ends are prescribed by the optimizer. For total rank $T$
between these ends, the difference of their $y$ coordinates is
$T+O(\delta)$ by the good-block property. Hence $B\sim G/(nf(x))$
and $z_B\to z(x)$ in (2). Any fixed candidate path with bounded
increments $m$ at the prescribed total places its interior knots
within $O(\delta)+O(1/n)$ of the nominal times $t_i$ in $y$.
More precisely, its knots differ from linear interpolation in grid
indices by $O_{w}(1)$ cells for bounded increments, so in $y$ they
differ by $O_w(1/n)$ from linear interpolation in $y$ (bounded
curvature of $F$). The interpolated levels differ from $t_i$ by at
most $2\delta$. Thus all these paths really have the prescribed
counts. Conversely any actual interior knot is a listed return.
There are no empty bins between the ends.

The minimizing increments are bounded for a fixed word, uniformly
as $n$ grows. In (2) the all-in-one competitor has $0\le m<T$.
Every denominator $k+m/B=l/B$ is positive and at most $2T$ for
large $B$. The positive quadratic terms therefore dominate the linear
terms uniformly. This gives a common finite candidate list, with
$A=L-BT$ in the finite set $0,\ldots,T-1$. At irrational $z(x)$,
primary comparisons stabilize except for identical rational coefficients,
where the moment convention of section 4 gives the exact eventual
ordering. This remains true along **every** sequence of positions
approaching $x$, and every choice of the prescribed endpoints.
Consequently the actual local least count lies between the minimum
and maximum, over $A$, of the fixed-end model's least count with
that convention. A cheaper replacement, or one at the same loss with
fewer bins, would contradict global optimality.

### 8. Order of limits

For each fixed word take these two bounds divided by $M$, including
zero for an empty retained part. For the upper bound add the trimmed
fraction, giving a bound at most one. For any finite word
list the comparison above holds uniformly away from small neighborhoods
of finitely many rational comparison values of $z$. This follows
from the coercive bound, the finite number of endpoint residues, and
the rational-function expansion. The neighborhoods have arbitrarily
small limiting crossing mass by strict monotonicity of $z(x)$ and
absolute continuity of $\mu$. The limiting bounds are piecewise
constant in $z$ on this finite list. Apply (4), then remove word
truncation using the bound by one for the count per gap. Finally
let $M\to\infty$. For almost every $x$ the trimmed version of Claim 1
with the secondary rule squeezes both expectations to $q_{\rm lin}(z(x))$.
Bounded convergence gives (3). Uniform integrability follows from
$m_G^-\le S$ in MC. $\square$

### What this leaves open

* [The renewal bounds](renewal-fifth.md) give $q_{\rm lin}(z)\asymp z^{1/5}$
  at irrational $z$ near zero. [The quantitative transfer](renewal-transfer.md)
  addresses a shrinking range of $d$ by controlling approximate paths.
* The limit here takes $G/n^2\to d>0$ first. The estimates deteriorate
  as $d\downarrow0$. They do not justify an exchange of limits or
  settle the numerical discrepancy in $c_*$.
* For irrational $z>1/3$ the extra rule is harmless by the new branch. Below $1/3$ it remains
  to decide whether different counts survive the primary equality
  tests with unequal higher moments. The definition of $q_{\rm lin}$
  avoids needing to decide this for (3).
* A locally constant rational $z(x)$ on a positive-length interval
  is outside the proof. For nonlinear densities even the secondary
  expansion may change. Nothing here treats a random pilot.
* Check the algebra with `python3 sim/transition/phase_check.py` from
  `oracle/`. It checks the exact objective change on 1,000 random
  integer configurations and the rational matching formula by exact
  dynamic programming on 729 short cases. Another 108 fixed-end cases
  check the integer-shift symmetry and the largest-gap correction
  against a constrained recursion. These tests do not verify
  the limit arguments.

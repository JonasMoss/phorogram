# Direct Poisson tests at good heights

**Paper reduction, no Lean proof.** Uses the cell count
(J) and lattice point argument of [tolerance](tolerance.md) §§3,5,
and Lemma D2 of [grid general](grid-general.md). We use the half-bin
test of [fine grid counts](fine-grid-counts.md) at the natural scale
on the given good tube. No affine clocks or observation-free margins
are required.

For $f(x)=1+s(x-1/2)$, $0<s<2$, put
$$
n^{8/9}\le G\le n^{1.525},\quad T=n^{1/3},\quad
h=(n^2/G)^{1/5},\quad H=h^2,\quad \nu=n/G=h^5/n,\quad
w=H/T^2,\quad J=T^2/h.
$$
Use $t=TF(x)$, $y=T^2t=nF(x)$, empirical count $N$ and fitted cumulative
count $P$. Take the least occupied count $m^-$ of a minimizer against
$f$ or the reflected Gaussian pilot with any measurable bandwidth in
$[c n^{-1/4},C n^{-1/5}]$. For the pilot consider only the retained spans
of [pilot second](pilot-second.md) §2. More generally use any $O(T)$
disjoint runs of complete bins on which the absolutely continuous
target has derivative in $[s/2,2s]$, provided those runs belong to a
single empirical-mass histogram on the full sample, keeping all run
endpoints, interior knots and counts there, and satisfying
$n\int(\widetilde H-f)^2\le C T$ for fixed $C$. Only on these runs
does that histogram have to agree with the original minimizer.

The energy condition holds with high probability for the stated
applications. Indeed the comparator of pilot second §2 bounds the cost
of the modified histogram by a constant times $T$ plus the sum of
squared empirical oscillations on bounded enlargements of the $T$
spatial cells in units of $T$ counts. The latter sum is $O(T)$ with
high probability by bounded fourth moments and finite range dependence
before conditioning, splitting into two halves with bounded
conditioning factor on either half as in (J). The oracle uses the
regular comparator directly. The retained-span comparator requires
only $T/G=o(1)$ for rounding here.

**Claim.** Fix positive $C_0,C_2,\gamma$. A bin with $k>0$ counts on $q$
grid cells is good if $v=k/q$ avoids the following neighborhoods of
reduced positive fractions:
$$
|v-p/r|< C_0/(h r^2),\qquad 1\le r\le C_0 h/\nu .
$$
Except on an event of probability $o(1)$, the implication
$$
|\{t\text{ on the runs in good bins}: |N(t)-P(t)|\le C_2 h\}|
\ge\gamma h\quad\Longrightarrow\quad m^-\ge c_\gamma J
$$
holds, with the constant also depending on the fixed bounds above.
There is no lower cutoff on $|N-P|$. This reduction assumes the displayed
supply of tube time.

## 1. Candidate sites

Here $n^{0.095}\le h\le n^{2/9}$, so $h/T\to0$, $\nu/h=h^4/n=o(1)$,
and $\nu=o(H)$. Discard times at which the bin height $a=k/(\nu q)$
differs from $f(x)$ by more than $1/h$. By energy they have total
$t$-length $O(h^2/T)=o(h)$. Remaining heights are between fixed positive
constants. Choose fixed $L\ge1$, $D\ge1$ sufficiently large and take
$$
W=2\lceil L H/(2\nu)\rceil,\qquad \beta=D\nu/h .
$$
Discard times within $A W$ grid cells of either bin end or
the bin's spatial midpoint for a large fixed $A$.
At most $C A L m^- w$ time is lost since only occupied bins matter.
Thus if $m^-\le\eta J$ with $\eta$ small, time at least $\gamma h/4$
remains in one orientation, left halves or right halves.

For a left-half time take the next $W$ successive grid sites. The last $W/2$ sites form the far half. Reverse for a right-half time. With $i$ counting cells
from the left bin end, let $U_i$ count the points in those cells.
A sufficient condition for a profitable split is
$$
0<vi-U_i<(s/2)(n/G^2)i(q-i).                       \tag{1}
$$
Indeed the signed right-minus-left height difference equals
$(vi-U_i)q/(\nu i(q-i))$, and twice the difference of target means is
at least $s q/(2G)$. Since $(n/G^2)W^2\ge L^2\nu/h$, the right side
of (1) is above $\beta$ for large $A$.

Use D2 with strip $\beta$ and window $W$, so
$\mu=\beta\sqrt{W/\nu}\sim D\sqrt L$, $\nu W\asymp H$,
$\beta W\ge DLh$, and $\beta=o(\min(1,v))$. Take $D,L$ so
$4/D\le C_0$ and $32/(DL)\le C_0$. The D2 exceptions are contained
in the stated neighborhoods, since reducing a fraction enlarges the
allowed error. Thus among sites in the far half of the window there
are at least $c\beta W\gtrsim h$ with $\{vi\}\in(0,\beta)$.
For the right half reverse orientation, count from the right end and
use $\{vi\}\in(1-\beta,1)$ with $0<U_i-vi<\beta$. The positive lower
bound on the target slope gives the same improvement in either case.

### Direct arithmetic check

Here is a self-contained proof of the two D2 estimates used here,
including the extension in [grid middle](grid-middle.md) with $D=1/8$.
Take $\beta\le1/8$, $D C_0\ge4$ and $L>64$. We have
$v\asymp\nu$, $W\nu\asymp h^2$ and $\beta W\to\infty$.

Dirichlet gives coprime $p,q$ with $1\le q\le W/2$ and
$|qv-p|\le 2/W$. Here $p>0$ since $vW\to\infty$.
If $q\le C_0 h/\nu$, goodness implies
$$
 2/W\ge C_0/(hq),\qquad q\ge C_0 W/(2h)> C_0 h/\nu,
$$
a contradiction. Thus $q\beta>C_0 D\ge4$. In any $q$ consecutive
indices subtract the initial phase. The phases are within $2/W$
of an equally spaced $q$-point set. Each open interval of length
$\beta$ therefore gets at least $q(\beta-4/W)-1\ge q\beta/2$ points
for large $n$. Complete groups cover at least half the $W/2$
indices of the far half, giving the lower bound in either orientation.

For the second moment we need
$$
 \sum_{1\le r\le W,\,\|vr\|_{\mathbb Z}<\beta}
       \min(1,(\nu r)^{-1/2})=O(1).
$$
Use the lattice $(r,vr-m)$ for integer $r,m$, of covolume one.
For $R=W,W/2,\ldots$ down to $R\ge1$ look in the centered box
with half widths $R,\beta$. If its points span the plane there
are $O(R\beta)$ of them. Triangulate their convex hull using all
points. Each triangle has area at least $1/2$ and $j$ points
give at least $j-2$ triangles. Thus such shells $R/2<r\le R$
cost in total $O(\beta\sqrt{W/\nu})=O(1)$ by geometric summation.

In the largest remaining box all points are collinear. If there are
any with positive first coordinate they are multiples of a primitive
$(q,qv-p)$ with $q>0$. Here $p>0$ since $v>\beta$ for large $n$.
Through index $R_*$ these multiples cost at most
$2\sqrt{R_*}/(q\sqrt\nu)$. For $q>C_0 h/\nu$ use $R_*=W$.
Otherwise $r|v-p/q|\le\beta$ forces $r\le\beta h q^2/C_0$,
giving a bound $2\sqrt{D/C_0}$. This proves the estimate uniformly
over the eligible slopes.

## 2. Survival at fixed knots and counts

In the rate-one Poisson process in $y$, prescribe all bin endpoints
and counts in the runs. In each bin define usability by the preceding
deterministic tests (good height, height close to $f$, distance
conditions, chosen orientation), together with the count tube using
**only** the increments since that bin end in the chosen direction.
For example in a left half we compare the actual count from the left
end to $v$ times the cell distance, without rounding. On the prescribed
counts these local tests agree with the original tube. No information
about the selected pilot is used.

At any deterministic usable time, conditional on its past, the
increment to any candidate site has Poisson mean comparable to $H$,
and the prescribed integer to make $U_i=\lfloor vi\rfloor$ on the
left or $U_i=\lceil vi\rceil$ on the right differs from the mean by
$O(h)$. Indeed the tube costs $C_2h$, and integrating the discrepancy
of heights over the window costs
$O(H(1/h+H/n))=O(h)$ since $h^3\le n$.
Hence each hit has conditional probability at least $c/h$ by Stirling.
After one hit, another $r$ cells later needs one integer increment,
of probability at most $\min(1,C/\sqrt{\nu r})$, with
$\|vr\|_{\mathbb Z}<\beta$. D2(b) bounds the sum by $O(\mu)=O(1)$.
Thus the hit count has conditional mean bounded below and second
moment bounded by a constant times the mean. The conditional chance
of a strict split test succeeding is at least $p>0$.

Here are details for converting duration to many trials. Let
$\Delta=C_f Lw$ dominate the window's $t$-length. Take a uniform
independent offset in $[0,\Delta)$ and test all times spaced by
$\Delta$ in that orientation. For each deterministic offset, trials
in a bin are predictable at their start, and their windows disjoint
up to endpoints. For some $\lambda>0$ with $e^\lambda(1-p)\le1$,
the expectation of $e^{\lambda Z_i}$ times the indicator of no hits
is at most one in each bin, where $Z_i$ counts usable trials, by
successive conditioning. This variable uses only the chosen half.
Imposing the bin count costs at most $C(1+\nu q_i)^{-1/2}$ from
the untouched half, uniformly in the observed count. Independence
across bins multiplies these bounds. The prescription of counts
outside the runs is unnecessary.

If usable duration is at least $\gamma h/4$, the average of $\sum_i Z_i$
over offsets is at least $\gamma h/(4\Delta)\ge cJ$. For a minimizer
on the prescribed runs there can be no hits for any offset by (1).
Jensen in the offset and the preceding expectation bound thus give
$$
\Pr(\text{counts realized, enough usable time, no hits})
\le e^{-c'J}\prod_i C(1+\nu q_i)^{-1/2}.
$$
Equivalently one can define no hits by forbidding every grid split
satisfying the candidate count condition at the stated margins.
All events used to bound the probability are determined by the
fixed chain and the point process alone.

## 3. Entropy for disjoint runs

Merge adjacent equal-height bins on each run. Equal occupied neighbors
were already impossible by least count. At most one empty bin remains
per run by monotonicity of heights. Thus there are at most
$M=m^-+O(T)$ bins to encode. Adjacent pairs in a run satisfy
$$
0<k'q-kq'\le 2s(n/G^2)qq'(q+q')
$$
by the merge test. Encode starts of runs, their numbers of bins
and the first bin in each at cost $\exp(O(T\log n))=\exp(o(J))$.
This allows data-dependent runs. For each subsequent bin the lattice
point count of tolerance §5 gives transition weight summed over a
dyadic class $Y\le q'/q_b<2Y$, $q_b=H/\nu$, at most
$$
C\sqrt Y\,(Y+q/q_b)^2 .
$$
In fact the determinant is a positive multiple of $\gcd(k,q)$ and
fixes $q'$ modulo $q/\gcd(k,q)$. The number of choices is at most
$C(n/G^2)Yq_b(q+Yq_b)^2$, giving this estimate after the Poisson
weight since $(n/G^2)q_b^3/\sqrt{\nu q_b}=1$.

Cell count (J) for the modified histogram bounds the number with
$q_i/q_b\ge Y$ for $Y\ge1$ by $C J/\sqrt Y$ with high probability,
since the left endpoints are separated at scale $Yw$ in $t$.
For $Yw>1$ simply use total length. The energy in (J) is bounded
by $C n\|\widetilde H-f\|_2^2=O(T)$ since $\inf f>0$.
Consequently the sum of positive dyadic levels is at most
$C M\log(CJ/M)$ for $M\le J$, by summing the minimum of $M$ and
the count bound. Only chains satisfying this deterministic budget
need be included. Nonpositive levels sum geometrically via the
factor $\sqrt Y$. Positive levels contribute at most an exponential
in their sum plus $O(M)$, including the number of their placements
and compositions by stars and bars. Thus for $M\le 2\eta J$ total
transition weight costs
$\exp(O(\eta\log(C/\eta))J+o(J))$. Choose $\eta$ small after all
other constants. The survival exponent wins even after both
orientations, the sum over bin counts and the $O(\sqrt n)$ cost of
conditioning the Poisson count on $n$. This proves the claim.

## 4. Long-bin extension

The claim still holds if **all** bins with $k>C_1h^3$ are counted
as good, for any fixed $C_1>0$, and if we count the tube only on
[PI](pilot-intermediate.md) survivor cells with $|a-f|\le n^{-0.32}$
(the latter restriction merely strengthens the hypothesis). The
proof continues to encode the complete runs, without splitting at
the survivor cell boundaries.

Indeed in a long bin at a candidate site, (1) has right side at
least $c_f A L C_1\nu$, since one factor $i,q-i$ is at least $q/2$
and the other at least $(A-1)W$. Enlarge $A$ until this exceeds
$2v$. In the middle third of the window take all integer ranks
$r$ with $r/v$ there in local cell coordinates. There are
$\asymp H$ of them. Use site $i=\lfloor r/v\rfloor+1$, asking for
count $r$. This gives $0<vi-r\le v$, hence a profitable split.
Reading from the right use $i=\lceil r/v\rceil-1$. Each prescribed
count is within $O(h)$ of its conditional mean, since $v=O(\nu)=o(h)$.
Thus the expected number of hits is at least $ch$. Different ranks at
the same site cannot both hit. After a hit, a rank $d\ge1$ later is
at cell distance at least $d/v-1$. If $d\ge2v$, the conditional chance
of that hit is at most $C/\sqrt d$. The other ranks contribute at most
$2v=O(h)$ in total. Summing up to $O(H)$ gives $O(h)$, so the second
moment is bounded by $Ch$ times the mean. Again the chance of a hit
is bounded away from zero, as required in §2.

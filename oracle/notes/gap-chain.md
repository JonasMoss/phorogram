# A short-block count bound conditional on good slopes

[AI referee report](../reviews/gap-chain.md)

**Paper reduction, no Lean proof.** Use [intermediate transfer](intermediate-transfer.md)
(IT), [renewal fifth](renewal-fifth.md) (RF), and [pilot intermediate](pilot-intermediate.md)
(PI). As there $f(x)=1+s(x-1/2)$, $0<s<2$, $T=n^{1/3}$. Take
$$
n^{0.10}\le h=(n^2/G)^{1/5}\le n^{0.135},\quad
H=h^2,\quad \nu=n/G=h^5/n,\quad b=\lceil h^{2.85}\rceil,\quad
M=\lceil h^{1.25}\rceil .
$$
Use the oracle or PI's same-sample reflected Gaussian pilot with
any measurable bandwidth in $[c n^{-1/4}, C n^{-1/5}]$. Work on
$[1/4,3/4]$, on PI's retained spans for the pilot. Count only occupied
downcrossings. At a knot assign either incident bin.

**Claim.** Fix the constants in the two rotation estimates RF (7),
including the interval length constant $B$. Call a crossing good if
its bin of count $k$ and slope $\alpha=$ grid cells per observation satisfies
$$
 k>C_1 h^3\quad\text{or}\quad \alpha\text{ satisfies RF (7)}.
$$
Here $C_1$ can be any sufficiently large fixed constant. For every
fixed $\gamma>0$, except on an event of probability $o(1)$,
$$
\#\{\text{good crossings}\}\ge\gamma T^2
\quad\Longrightarrow\quad m^-\ge c_\gamma T^2/h .
$$
The constant also depends on the rotation bounds and $f$. This
reduction does not establish the supply of good slopes.

## 1. Partial edges on a renewal word

Fix small $\epsilon,\tau>0$. For $M$ iid Borel gaps let the word run
from rank zero through rank $D$, the sum of its gaps. With probability
at least $1-\epsilon$ the following test passes for large $n$.
Automatically pass if $D>2b$, which cannot occur in our application.
Partition $[0,D]$ at any subset of interior returns. The first and
last pieces may be restrictions of larger edges. Specify their full
integer endpoints, extending beyond the word by at most $n$, and
their full slopes. This includes one piece extending on both sides.
All edges have full rank lengths $1\le k\le n$, slopes
$0<\alpha\le C/\nu$, $k\alpha$ integral. Between consecutive full
interior edges only, impose
$$
0<\alpha_i-\alpha_{i+1}\le C h^{-5}(k_i+k_{i+1}).
$$
At each return strictly inside a piece let $r$ be its offset from the
**full** left endpoint. Forbid an integer $a$ with
$$
0<a-\alpha r<\min(2,c h^{-5}r(k-r)).                 \tag{1}
$$
The test asserts that every such partition with at least $\tau M$
good interior returns has at least $\delta M/h$ pieces, where
$\delta>0$ depends on the fixed constants. Returns at piece
endpoints are excluded from this test.

Choose $A>2$ with $c A(A-1)>3B$ and $c A C_1/2>2$. A good return
at least $AH$ from both ends of its piece is usable. If $k>C_1 h^3$
the larger distance to a full endpoint is at least $k/2$, so (1)
holds immediately. Otherwise apply RF §4 at the full offset $r$.
The translated interval $[1-2B/h,1-B/h]$ for the fractional part of
$\alpha(r+l)$ guarantees (1) at a return $l\le\lfloor H\rfloor$
ranks later. Both moment estimates use only RF (7) for this slope.
A hit has probability at least $p>0$ within the next
$R=\lceil C_3h\rceil$ gaps, even in the renewal bridge to the
**piece** endpoint, by the monotone renewal mass ratio in RF §4.
Neither endpoint outside the word is conditioned to be a return.

By RF §5 choose $C_4$ so with probability at least $1-\epsilon/3$
at most $\tau M/4$ returns have more than $C_4 h$ neighbors within
$2AH$. Each piece endpoint covers at most $C_4 h$ noncrowded returns
within $AH$. Thus a partition with $m<\delta M/h$ pieces as above
has at least $\tau M/2$ usable returns for small $\delta$.
For a deterministic candidate prescribe the returns at piece ends
including $D$, without conditioning on the number of gaps. By the
stopping argument of RF §5 the chance of survival with this many usable
returns is bounded by
$$
\left(\prod_i u_{d_i}\right)\exp(-c_\tau M/h)
$$
where $d_i$ are the restricted piece lengths. Each trial uses at
most $R+1$ usable returns and survival probability at most $1-p$.
Usability depends on deterministic piece data and the current return
only. Dropping the requirement that $D$ is the $M$th return only
increases the bound.

Apply RF (4) to transitions between interior pieces at scale $JH$.
Markov gives level budget $C_\epsilon M/(h\sqrt J)$ except with
probability $\epsilon/3$. The outside pieces cost only a polynomial
factor for all lengths, offsets and slopes, dropping their weights.
The first interior edge costs another polynomial factor.
RF (5) sums the remaining weights at level $a$ at cost
$C h^{-5}(2^a JH)^{5/2}=C 2^{5a/2}J^{5/2}$ per transition.
Summing level strings as in RF (6), including all $D\le 2b$ and
$m<\delta M/h$, bounds the probability on the budgets by
$$
n^{C'}\exp\{(M/h)(-c_\tau+C'_\epsilon/\sqrt J+
C''\delta(1+\log J))\}.
$$
Choose $J$ large and then $\delta$ small. This is $o(1)$ since
$M/h\ge n^{0.025}$. The test follows.

## 2. Applying the test without trimming

Use IT §2 with PI's cell deletions for both fits, taking $d_n=n^{-0.26}$.
Indeed $s/T=o(d_n)$ and the number of offending cells is
$O_P(T^{-1}d_n^{-2})=o_P(T)$. PI's smoothing and alternation arguments
pay $o_P(T^2)$ crossings for all deletions. For the oracle take $g=f$.
In $y=nF(x)$ use blocks of length $b$ and affine clocks as there, with
$\rho=C_f\max(b^2/n,\nu)$ large enough to cover both affine approximation
and two grid steps. All needed estimates hold since
$$
 b d_n^2=o(1),\qquad
 \rho\sqrt b=O((h^{7.125}+h^{6.425})/n)=O(n^{-0.038125}),\qquad
 M\log^{3/2}n/\sqrt b=o(1).
$$
Also $b=o(T^2)$, so PI's deletion enlargement remains valid.
No comparison between slopes of distant bins is needed.
The tube bound supplies $J_{\rm act}=O_P(T^2\sqrt{\log n/b})$
blocks meeting a crossing. The central crossing count is bounded by
$C_f' T^2$ with high probability by the crossing limit used in IT
and PI.

On each such block use **at most three** intervals. Treat each bin
straddling a boundary separately, using the affine clock for its
intersection with the block. If one bin covers the block use it just
once. The remaining complete bins form one interval served by one
clock, since their heights vary by $O_f(b/n)$ by the adjacent merge
bound of IT or PI. In all cases the rank times of the fit differ from
nominal times by at most $2\rho$ after mesh rounding. Restrict to
integer ranks attained in the interval, assigning shared endpoints
once. Each interval has rank span at most $2b$ by the height cutoff.
All chosen intervals and clocks are covered by the simultaneous IT §2
estimates, including nominal times just outside a block by unit padding.

For each interval group the nominal returns into disjoint words of
$M$ gaps. IT §2 items 1–2 discard $O(\log n)$ dirty indices per
interval. Drop all words meeting them in closed rank span, including
dirty actual returns absent from the nominal list. With incomplete
words and interval endpoints the cost is
$O_P(J_{\rm act} M\log n)=o_P(T^2)$ crossings. On every remaining word
the return lists agree and knots in its interior are returns.
Item 3 applied to the new test bounds failed words out of $q$ complete
ones by $\epsilon q+C\sqrt{q\log n}$. This holds simultaneously by the
same Poisson likelihood and prefix argument. Summed over intervals,
the total number of complete words is at most $(C_f'+1)T^2/M$ with
high probability, since the lists differ by only $O(\log n)$ indices
per interval. Hence the cost of test failures in crossings is at most
$$
\epsilon (C_f'+1)T^2+O_P(\sqrt{M J_{\rm act} T^2\log n})
=\epsilon (C_f'+1)T^2+o_P(T^2).
$$
Conventions about shared word endpoints cost $O_P(T^2/M)$.

The fit restricted to a clean word meets the test hypotheses. Complete
interior edges obey the adjacent slope bound by the strict merge
comparison for a least-count fit, exactly as in IT and PI. The
forbidden split (1) would preserve counts because $5\rho$ covers
the clock error and the shift. Its gain is positive by IT §3, using
$s/2$ for the pilot on a retained span. This uses the actual full
bin even when an endpoint is outside the block. The bin lies inside
the retained span because its boundaries are knots of the original fit.

If $m^-\ge\gamma T^2/8$ there is nothing to prove. Otherwise discard
crossings at knots at cost at most $m^-+1$ on the positive spans
(up to $O(T)$ span endpoints). Choose $\epsilon,\tau$
so $(\epsilon+\tau)(C_f'+1)<\gamma/4$. On the event in the claim,
with the preceding high probability estimates, at least
$\gamma T^2/(3M)$ clean passing words have at least $\tau M$ good
interior returns. Each gives at least $\delta M/h-1$ knots strictly
inside that word. Their interiors are disjoint, so summing proves
the claim. In particular a boundary bin alone cannot account for such
a word. No bound on its total crossing count was assumed.

**Overlap.** This reduction alone also holds for $n^{0.095}\le h<n^{0.10}$.
Replace $0.025$ by $0.02375$ in the lower bound on the exponent of
$M/h$. All other error bounds still vanish. This allows overlap with
the logarithmic cutoff of IT whenever the slope supply also extends.

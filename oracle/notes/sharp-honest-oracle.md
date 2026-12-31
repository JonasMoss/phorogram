# Sharp asymptotics for the honest histogram oracle

See [The universal Brownian histogram constant](brownian-constant.md)
for stronger bounds, a uniform boundary error estimate and numerical results.

Let X_1,...,X_n be iid on [0,1] with a fixed nonnegative C¹ density f.
For any finite interval partition P, H_P has height P_n(I)/|I| on I.
Use left-closed, right-open bins (include 1 at the end). Put

    R_n = E inf_P ||H_P - f||²_2.

Partitions can use the entire sample and f. No bound on their size is imposed.
The infimum is measurable by approximating internal knots from the left by
rationals, preserving membership for a given finite sample.

**Theorem.** For standard Brownian motion W, define

    A(T) = E inf_P sum_{I in P} [ |I|³/12 + (Δ_I W)²/|I| ],

where P ranges over finite partitions of [0,T]. Then

    C = lim_{T→∞} A(T)/T = inf_{T>0} A(T)/T,
    lim_{n→∞} n^(2/3) R_n = C integral_0^1 (f |f'|)^(2/3) dx.

Here 0 < C < 3/(2 cube_root(6)). Neither existence of an optimal finite
partition nor convergence of the number of knots is asserted. The proof
also applies to deterministic candidate grids of mesh o(n^(-1/3)) including
the endpoints, as detailed below. The numerical value of C remains open.

## 1. Two boundary conditions

For an interval I put B_f(I) = integral_I (f - avg_I f)². Its exact
contribution to the loss is

    B_f(I) + [Δ_I Z_n]²/|I|,    Z_n(t) = P_n([0,t)) - F(t).

On a block take either the usual infimum (pinned), or the relaxed infimum
(free) obtained by omitting the discrepancy term on the first and last
pieces of each partition. Keep all approximation terms. If there is only
one piece its discrepancy is omitted just once.

For any deterministic tiling, the sum of free optima is a lower bound
for the global optimum. Indeed cut each global bin at block boundaries.
The best constant error B_f can only decrease in total. Every piece whose
discrepancy is retained is an intact global bin. Conversely the sum of
pinned optima bounds the global optimum from above by concatenation.
These comparisons are pathwise and do not require independent blocks.

## 2. Fixed-block convergence

Put h=n^(-1/3). Take any sequence of blocks starting at x_n→x and of
length h T_n with T_n→T>0. In coordinates t in [0,T] use the map
y(t)=x_n+h r_n t, r_n=T_n/T. Define

    g_n(t) = [f(y(t))-f(x_n)]/h,
    U_n(t) = n^(2/3) [Z_n(y(t))-Z_n(x_n)].

Multiplying the exact loss by n gives on every coordinate interval J

    r_n B_{g_n}(J) + (Δ_J U_n)²/(r_n |J|).

We have uniform convergence g_n→f'(x)t. Also U_n converges in law to
sqrt(f(x)) W on [0,T] with continuous limit (uniform convergence under
coupling). Here is one derivation. Write p_n for the probability of the
block and K for its binomial count. For f(x)>0, p_n/h→Tf(x). Conditional
on K, generate the local observations using independent uniforms and the
conditional CDF q_n(t)→t/T uniformly. Then U_n is the sum of

    n^(-1/3) sqrt(K) times a uniform empirical bridge evaluated at q_n(t),
    n^(-1/3) (K-np_n) q_n(t).

By the uniform empirical process CLT and the binomial CLT these converge
to sqrt(Tf(x)) times independent bridge and linear normal components.
Independence in the limit follows by conditioning on K, since K tends
to infinity in probability and the uniforms are independent of K. Their
sum has the asserted Brownian law. When f(x)=0 the expected supremum is
at most 4 n^(-1/3) sqrt(n p_n)=o(1) by symmetrization and the maximal
inequality for partial sums of signs (see honest-oracle.md). For formal
coupling use the right-continuous versions in Skorokhod space and the
representation theorem. Their uniform difference from the left versions
is at most n^(-1/3) almost surely. In the optimization retain the original
left versions, recovered by taking left limits at internal points.

**Continuity of both infima.** Work on a uniformly convergent realization.
Testing any fixed finite partition proves the upper limit inequality.
For the reverse inequality, take near minimizers and fix delta>0. Repeatedly
merge neighbors of combined length at most delta until no such pair remains.
There are at most 2T/delta+2 pieces. For pinned costs the discrepancy sum
cannot increase by Cauchy-Schwarz. For free costs a merge touching a free
end has zero new discrepancy, so the same holds. Every changed final piece
has length at most delta. Since the g_n have a common Lipschitz bound L,
the total increase of the scaled approximation term is at most

    (sup r_n) L² T delta².

Along a subsequence realizing the liminf take a further subsequence with
fixed piece count and convergent knots. Delete collapsed pieces. All
positive-length terms converge by uniform convergence and continuity of
the limiting paths. Collapsed terms are nonnegative, and a surviving
piece newly at the boundary can only lose its discrepancy charge. Thus the
limiting optimum is no greater than the liminf plus the displayed error.
Let delta decrease to zero. This argument avoids any minimum spacing or
assumption about the number of microscopic bins.

Convergence holds in expectation. The one-piece competitor bounds both
nonnegative optima by a bounded deterministic term plus a constant times
n^(-2/3)(K-np_n)². Its second moment is uniformly bounded by the binomial
fourth moment bound 3(np_n)²+np_n for the centered count, since p_n=O(h).

Consequently the limiting expected pinned and free costs are respectively
A_{a,b}(T), D_{a,b}(T), defined by the two conventions applied to

    a² |J|³/12 + b (Δ_J W)²/|J|,    a=|f'(x)|, b=f(x).

These functions are continuous in (a,b) on compact sets by the same
continuity argument and the integrable one-piece bound. Hence the error
in the expected local limit is uniform over block starts as T_n→T:
otherwise a violating sequence has a convergent subsequence of starts.

## 3. Removing the Brownian boundary conditions

**Lean:** the limits of A(T)/T and D(T)/T and the bracket D(T)/T ≤ C ≤ A(T)/T, with a simpler proof
([`sharpC_brownian`](../lean/BrownianC/Main.lean), [`sharpC_brownian_open`](../lean/BrownianC/Main.lean),
[`sharpC_bracket`](../lean/BrownianC/Main.lean)).

Write A=A_{1,1}, D=D_{1,1}. Concatenation gives subadditivity of A by
stationarity of increments. The one-piece bound A(s)≤1+s³/12 controls
bounded remainders, giving the stated limit by tiling with intervals of
any fixed length. Likewise D is superadditive by cutting as in Section 1.

We prove A(T)-D(T)=o(T). Take T≥4 and a measurable free partition within
1 of its pathwise infimum (enumerate rational internal knots). Denote its
cost by V. Unit-length pieces and a remainder give E V=O(T). Every piece
has length at most M=(12V)^(1/3), so E M²=O(T^(2/3)).

Retain all knots in [1,T-1]. If there are any, replace the portions from
each endpoint to the nearest retained knot by equal pieces of lengths
between 1 and 2 (use floor of the distance as the count). Each replaced
length is at most 1+M. Between retained knots all charges were already
paid. If no knot is retained, one piece spans (1,T-1), so T≤2+M and we
can replace the whole partition in the same way.

Let S_T be the supremum of |W(t)-W(s)| for distances at most 2 in [0,T].
The added cost is bounded by a universal multiple of (1+M)(1+S_T²).
Cover such pairs by windows [j,j+3] starting at integer j. The reflection
principle and union bound give P(S_T>u) ≤ 4(T+1) exp(-u²/24), hence
E S_T^4=O(log²(T+2)) by tail integration. Cauchy-Schwarz now gives

    0 ≤ A(T)-D(T) ≤ 1 + O((1+T^(1/3)) log(T+2)) = o(T).

In particular D(T)/T ≤ C ≤ A(T)/T for every T. For a>0, b>0, Brownian
scaling with length multiplier l=(b/a²)^(1/3) gives exactly

    A_{a,b}(T) = b A(T/l),     D_{a,b}(T) = b D(T/l).

Both costs divided by T therefore tend to C (ab)^(2/3). If b=0,
arbitrarily fine partitions give zero infimum. If a=0 the expected pinned
cost is at most b by using one piece. This handles stationary points,
flat regions and zeros without any integrability assumptions on 1/f.

## 4. Global limit

Tile [0,1] by k=ceil(1/(hT)) equal blocks. For fixed T their rescaled
lengths converge to T. By Sections 1 and 2 and Riemann sums,

    integral D_{|f'|,f}(T)/T
       ≤ liminf n^(2/3) R_n ≤ limsup n^(2/3) R_n
       ≤ integral A_{|f'|,f}(T)/T.

Indeed n^(2/3)/n=h and kh→1/T. For T≥1 a unit partition plus remainder
bounds both integrands by 2(a²/12+b). Dominated convergence as T→∞
proves the theorem. For deterministic grids of mesh o(h), snap the
tiling boundaries to nearest grid points. The rescaled lengths still
converge uniformly to T. In the pinned upper bound snap each fixed
finite test partition to the local grid in Section 2. The unrestricted
lower bound still applies. This includes all fixed positive multiples of n
as grid sizes, but gives no finite-n discretization error rate.

## 5. Nondegeneracy and strict improvement

Positivity follows by applying the theorem to f(x)=1/2+x and the
positive lower bound in honest-oracle.md. Alternatively D(1)>0 almost
surely: if free costs tended to zero then the maximum piece length would
tend to zero by the cubic term. Between the first and last internal knots,
Cauchy-Schwarz would force the net Brownian increment to tend to zero,
contradicting W(1)≠0 and continuity.

Let s=6^(1/3). On [0,s] choose between one piece and its two halves
after observing W. Splitting saves s³/16 in approximation cost and adds
a chi-square(1) discrepancy (the squared standardized contrast of the
two increments). Hence

    C ≤ A(s)/s ≤ 3/(2s) - E[(3/8 - chi-square(1))_+]/s < 3/(2s).

This strict gain needs only a single adaptive binary decision per block.
The full optimal Brownian value is not evaluated by this bound.

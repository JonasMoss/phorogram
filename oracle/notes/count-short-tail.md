# Tightness and the two ends of the microscopic count profile

**Paper argument, unreviewed.** This concerns the two auxiliary models
in [constant bridge](constant-bridge.md) (CB). It uses the paper inputs
there, including [limit constants](limit-constants.md) (LC) and the
identification of $\kappa$. The return estimates use
[renewal fifth](renewal-fifth.md) (RF). No Lean proof is claimed.

Write $\mu_u$ for the Gaussian mean bin intensity per unit natural time,
multiplied by $\sqrt w$ and pushed to durations $x=l/w$, $w=u^{2/5}$.
Write $\nu_z$ for the return mean edge intensity per elementary gap,
multiplied by $h$ and pushed to $x=k/H$, $h=z^{-1/5}$, $H=h^2$.
Always take the long interval limit first. Use CB's tie convention
(least count for returns, with remaining ties resolved within cycles).
The total masses are $\psi(u^3)/u^{4/5}$ and $h q(z)$ respectively.
For either measure $\lambda$ put
$$
P_\lambda(D)=\int\min(1,x/D)\,d\lambda(x).
$$

**Claims.** Uniformly for small parameters,
$$
\int(1+\log_+(1/x))\,d\lambda(x)\le C,\qquad
\lambda([D,\infty))\le C/\sqrt D\quad(D\ge1).                  \tag{1}
$$
Also, with $c=\sqrt{2/\pi}$,
$$
\sqrt D\,P_{\mu_u}(D)\to2c\kappa,\qquad
\sqrt D\,P_{\nu_z}(D)\to2c                                      \tag{2}
$$
whenever $D\to\infty$, $u\to0$, $Dw\to0$ on the Gaussian side,
and $D\to\infty$, $z\to0$ on the return side. Replacing $P$ by
$\lambda((D,\infty))$ halves both limits, by taking secants of the
concave function $D P(D)$ at $(1\pm\epsilon)D$ as in CB §4.
In particular (2) removes the logarithmic and power restrictions
on the growing cutoffs in CB. It describes the large-duration tails
of **every** subsequential weak limit. The missing comparison at
bounded microscopic durations is discussed below.

## 1. A bound on the sum of logarithms

Work first with finite chains, of Gaussian length $\ell=nu$ or
$M$ elementary gaps. Write $J=\ell/\sqrt w$ or $M/h$, and $L=w$ or
$H$, respectively. For successive lengths $k,l$ in the original units
let $b$ be the least nonnegative integer such that $k+l\le 2^b L$.
Write $S$ for the sum of these levels over the chain.

The optimizing chains satisfy
$$
\mathbb E S\le C J+o(J),\qquad
\mathbb E\#\{l\ge DL\}\le C J/\sqrt D+o(J)                    \tag{3}
$$
at fixed resolution and fixed $D\ge1$. For returns this follows from
RF (4) and $\mathbb E\min(1,K/t)\le C/\sqrt t$ for $t\ge1$.
For Gaussian chains the expected count of bins of length at least
$t\le1$ is at most $C(\ell+1)/\sqrt t+o(\ell)$ for fixed $u,t$.
Their left ends are $t$-separated zeros of the residual. Apply LC
Lemma 5 with block size a power of four in $[t/4,t]$, extending the
chord constantly to the next integer. The event of energy above
$4\ell$ has probability tending to zero by the regular comparator
with bins of length near one, and the count is at most $n$. For
$t>1$ use $\ell/t$ deterministically. Each transition above $2^a L$
has a neighbor length above $2^{a-1}L$, with multiplicity at most two.
Sum over $a\ge0$ (only finitely many scales below one at fixed mesh).

Here is the estimate that will also pay for the simultaneous split
tests in §§2–3. For each candidate chain satisfying the merge tests,
with $m$ edges of scaled lengths $x_i$, assign the weight
$$
B=\rho^{m-1}2^{-4S}\prod_{i=2}^m\max(1,x_i^{-1/4}).
$$
For an absolute $0<\rho<1$ sufficiently small, the **expected sum**
of $B$ over all candidates is at most polynomial in $n$ or $M$.
Candidates for returns are as in RF §2, with ranks bounded by $M^4$,
prescribed integer increments satisfying free rounding, and all
prescribed ranks required to be returns. The terminal renewal index
is unrestricted. For Gaussian chains prescribe just the knot times,
and require the merge inequalities for their observed slopes.

Indeed, put $R=2^b L$. Given the previous Gaussian edge and the past
up to its end, the next slope has density bounded by $C\sqrt l$.
The merge test requires the slopes to differ by at most $(k+l)/2$,
by subtracting the merged cost. Thus at level $b$ the sum including
the length weight is bounded by
$$
C R\sum_{l\in u\mathbb N,\ 0<l\le R}\sqrt l(R/l)^{1/4}
\le C R^{5/2}/u=C2^{5b/2}.
$$
For returns fix $U$. The probability of prescribed ranks is the
product of renewal probabilities. In RF (5) the contribution of
$T/2<l\le T$, $T=R,R/2,\ldots$, $T\ge1$, is at most
$CzR^2\sqrt T$. The extra factor is at most $(2R/T)^{1/4}$.
The geometric sum is $O(zR^{5/2})=O(2^{5b/2})$. This step uses
strict exclusion of equal rational slopes. In both cases summing
against $\rho 2^{-4b}$ gives at most $1/2$. Iterate over extensions
and sum over chain lengths. There are only polynomially many first
edges by the horizon bounds and free rounding.

For the optimum, $\log B$ is bounded above by the log of one plus
the candidate sum. Its expected positive part is $O(\log(n+1))$ or
$O(\log(M+1))$ by Jensen, restricting in the latter case to
$T_M\le M^4$. The omitted event has probability $o(1)$ by RF §2,
and costs $o(J)$ for counts and short logarithms at fixed $z$ since
$m\le M$, $x_i\ge1/H$. To absorb the negative multiple of $m$ in
$\log B$, one may use the known count bounds. Alternatively repeat
the candidate estimate with base $L'=\epsilon L$, levels relative
to $L'$, no length weights, and $\rho=2$. The extension sum is then
$O(\epsilon^{5/2})$, and (3) for these levels holds with constant
$C/\sqrt\epsilon$ for small parameters. This gives $\mathbb E m=O(J)$
in the long interval limit. The first edge has bounded short logarithm
at fixed resolution. Taking expectations in the original weight
therefore proves (1).

We use the following consequence. Suppose for each candidate a
nonnegative statistic $Y$ satisfies
$$
\Pr(\text{survives all splits and }Y>t\mid\text{candidate data})
\le C_0 e^{-t},\qquad t\ge0.
$$
Condition on the prescribed Gaussian knot values or on the prescribed
ranks being returns at fixed $U$. The merge tests and $B$ are then
known. On multiplying $B$ by $e^{Y/2}$ and restricting to survivors,
its expected sum still has a polynomial bound by tail integration.
Apply Jensen again, using $\log B\ge-C(S+m)$, to obtain
$$
\limsup_{J\to\infty}\mathbb E Y_{\rm opt}/J\le C.              \tag{4}
$$
For returns this is on $T_M\le M^4$. No optimality or terminal
renewal index is imposed in the conditional distribution.

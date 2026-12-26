# A finite lower bound for the fast-width bias

[FastBias.lean](lean/Penalised/FastBias.lean) and
[FastCell.lean](lean/Penalised/FastCell.lean) work in
`OracleCount.Penalised.Extreme.Fast.Bias`. They prove a deterministic
step towards [equation (3)](notes/width-optimal-price.md#3-deterministic-bias-and-matching-constructions).

## Finite theorem

Let $D$ be any partition of $[0,1]$, $Z$ a finite set of cuts,
$d>0$, $u\ge0$. Write $N=\#D$, $J=\#Z$ and
$$
B=d^2\sum_{I\in D}F_I,\qquad U=d^{-1}\sum_{I\in D,\ |I|>u}v_I .
$$
Suppose $F_I\ge0$ decreases in total under splitting and $0<v_I\le V$.
For an integrable profile $m$, require on every interval containing no
cut in its interior that
$$
0\le a_I=\int_I m\le C|I|,\qquad a_I^3\le12v_I^2F_I .
$$
Take $C,V\ge0$. Put $R=\int_0^1 m-Cu(N+J)$ and $W=U+2VJ/d$.

* `tangent` gives $3t^2R\le12B+2t^3W$ for every $t\ge0$.
* `count_floor` gives $W\ge M_0/t$ if $M_0\le R$, $t>0$ and
  $12B\le t^2 M_0$. This step allows $U=0$.
* `lower` gives $B\ge M_0^3/(12W^2)$ for $0\le M_0\le R$ and $W>0$.
* `lower_error` gives, for $0\le M\le\int_0^1m+\varepsilon$ and $U>0$,
$$
B\ge\frac{M^3}{12U^2}
-\frac{(M/U)^2}{4}\bigl(\varepsilon+Cu(N+J)\bigr)
-\frac{(M/U)^3}{3}\frac{VJ}{d}.
$$

The proof inserts cuts into an auxiliary partition. Each insertion costs
at most two new long weights and one more short-bin allowance. The
original partition can have a minimum width even when the auxiliary
one has arbitrarily short bins. On a long cell the cubic tangent follows
from $(da_I-tv_I)^2(da_I+2tv_I)\ge0$.

## Local hypotheses

For continuous $f$ and $\phi\circ f$, `certificate` uses
$v_I=\bar f_I^\alpha$ and $F_I=\int_I\phi(f)-|I|\phi(\bar f_I)$.
Assume $0<f^\alpha\le V$, $0\le m\le C$ and a supporting slope
$\psi$ for $\phi$ on the range of $f$. On each interval free of interior
cuts, supply $k\ge0,s,q$ such that

* the tangent residual at $\bar f_I$ dominates $k(f-\bar f_I)^2$,
* $(f(x)-f(y))^2\ge s^2(x-y)^2$ throughout the interval,
* $m\le q$ in the interior and $q^3\le v_I^2ks^2$.

The average is attained at some $y\in I$. Integrating $(x-y)^2$
gives at least $|I|^3/12$. The mean value theorem (`secants`) supplies
the second condition from $|f'|\ge |s|$ on the open interval.
`square_certificate` specializes the result to `SharpRisk.bias` with
$\alpha=1$, $k=1$, using derivative bounds directly.

## Remaining step for (3)

With $u=1/(d\Lambda^6)$, $N=O(d)$ and $J/d=o(e_n)$, the geometric
errors are $o(e_n)$. For fixed positive target mass and bounded bias,
`count_floor` then supplies a positive lower bound on $U$ once a profile
approximates that mass. Constructing profiles for the power divergences
with $\varepsilon=o(e_n)$, proving these asymptotics in Lean and
constructing matching partitions remain open.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedBiasCheck.lean` from the repository root.

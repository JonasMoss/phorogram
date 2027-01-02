# A neighbourhood from one validated point

This backup argument uses only the [centre validation](knot-test.md).
It needs no new sampling. Put $t=\delta^{3/2}$, $s=\lambda/t$,
$t_0=1.58^{3/2}$, $s_0=0.24/t_0$, $q=0.225$. Write $K_*$ for the
liminf expected excess noise per original length, and $R$ for the
liminf expected loss per original length.

**Transfer.** For $1.98\le t\le2$ and $0\le\lambda\le0.25$,
the same 99% confidence event gives simultaneously
$$
 K_*\ \ge\ \frac{t_0}{q\delta}
 [0.00362-3.1|t-t_0|-|s-s_0|].
$$
In particular $K_*>0.00126$ on
$[1.5796,1.5804]\times[0.238,0.242]$ in floor and price.
Indeed $|t-t_0|<0.000755$ and
$|s-s_0|\le0.002/1.985+0.24(0.000755)/1.985^2$ there.
The positive region of the displayed bound consists of four triangles
in $(t,s)$ around their common vertex, intersected with the domain.

## An a priori slope bound

On a common floor-one horizon $D$, let $P$ optimise the
[score](knot-tilt.md) $F=N/t-tB-2X-sm$. For **every** partition
with widths at least one, including data-dependent ones, we have
$$
 \sqrt{E N}\le(1+2\sqrt{0.847})\sqrt{\lceil D\rceil}.
$$
To see this, linearly interpolate Brownian motion on the integer
grid extended to $\lceil D\rceil$. The squared increment norm
$\sum (\Delta W)^2/l$ for the interpolant is bounded by its
integrated squared slope by Cauchy–Schwarz, of mean $\lceil D\rceil$.
For the residual, the squared norm is bounded by four times the sum
of squared residuals at all cuts including endpoints. Each half-open
unit cell contains at most one cut. The residual vanishes at integers.
The squared absolute supremum of a unit bridge has mean at most
$\int_0^\infty\min(1,2e^{-2x})\,dx=(1+\log 2)/2<0.847$
by one-sided bridge reflection. Apply the triangle inequality in
quadratic mean.

Refine each bin of $P$ of length $l$ into $\lfloor l\rfloor$ equal
bins to obtain $P'$. Write $n,n'$ for the step functions of noise
averages and $b,b'$ for the projections of the identity function.
The gain in unpenalised fitted energy is the squared norm of
$t(b'-b)+(n'-n)$ by orthogonality, at most $\lambda D$ by
optimality. Orthogonality also gives
$$
 t^2 B_P+N_P=t^2B_{P'}+\|t(b'-b)\|^2+\|n\|^2
 \le t^2D/3+(\sqrt{N_{P'}}+\sqrt{\lambda D})^2.
$$
Consequently the slope $S(P)=(B_P+N_P/(tt_0))/D$ satisfies
$$
 1/12\le E S(P)\le
 1/3+(1.5+2\sqrt{0.847})^2/1.98^2+o(1)<1/12+3.1
$$
for sufficiently large $D$, by the preceding norm estimate. The
same bound holds for the centre optimiser $P_0$, using $t_0$ in the
refinement estimate and the same denominator $tt_0$ in $S$.

## Transporting the score difference

The actual centre test gives $EH\ge0.00362$ at 99% confidence:
the proof of the product bound applies directly under $EH\le a$.
On that event the liminf of $E(\max F_0-\max G_{q,0})/D$
is at least 0.00362 by the block comparison. Pathwise, testing $P$
in $G_{q,0}$ and using $F(P_0)\le F(P)$ gives
$$
 \frac{\max F_0-\max G_{q,0}}D
 \le (t-t_0)(S(P_0)-S(P))
 +(s-s_0)\frac{m_{P_0}-m_P}D+\frac q{t_0}\frac{N_P-m_P}D.
$$
Take expectations, use the slope bound and $0\le m\le D$, and
convert $D$ to original length $\delta D$.

### Wider interval if only the risk matters

On the same event $R\ge0.829$ for $1.577\le\delta\le1.5803$
and $0.238\le\lambda\le0.242$. Otherwise take a sequence with
mean risk per original length below 0.829. Along it
$ES(P)\le0.829\delta/1.98^2<1/12+0.26$.
For $t<t_0$ this replaces 3.1 by 0.26 in the transfer inequality
along that sequence. Indeed the slope term then needs only the upper
bound for $ES(P)$ and the lower bound for $ES(P_0)$. For $t\ge t_0$
keep 3.1. In both cases the total subtraction inside the bracket is
below 0.00284, using $|s-s_0|\le0.002/1.98+0.24|t-t_0|/1.98^2$
and $t_0-t\le0.00566$ on the left, $t-t_0\le0.000566$ on the right.
The liminf excess on that sequence therefore exceeds 0.004, which
contradicts the deterministic inequality that risk is at least
$3/(2\sqrt[3]6)$ plus excess.

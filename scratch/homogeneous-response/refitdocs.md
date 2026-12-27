## A uniform gap for independent refitting

**Theorem (Lean).** In the unit-slope experiment with continuous
Brownian paths and measurable evaluations, there are absolute $c,A>0$
such that for $L\ge A$, on one measurable event of probability at
least $1-A/L$,
$$
 B+m+e_L\ \ge\ (r_*+c)L
$$
simultaneously for **every** feasible partition, $0<\delta\le L$
and $\lambda\ge0$. Here $e_L$ is the global penalised score deficit.
For any such choice, even with floor and price chosen from the data,
$$
 E(B+m)+E e_L\ \ge\ (r_*+c)(L-A).
$$
The expectation bound allows infinite expectations and requires $B+m$
to be measurable. [§Free.Refit.independent§ and §Free.Refit.independent_mean§](../lean/HaarRisk/KnotRefit.lean)
prove these statements for the conditional cost $B+m$. As throughout
this note, the identity with the mean loss on a fresh sample follows
by taking the variance of each independent Brownian increment at the
frozen cuts. No human has read this.

Thus the strict asymptotic gap holds in expectation if $Ee_L=o(L)$,
and with probability tending to one, with any smaller margin, if
$e_L=o_P(L)$. In particular, for the original fit at fixed parameters,
$$
 R(\delta,\lambda)\ge r_*+c+\liminf_L K_L.
$$
To approach $r_*$, some fits would have to save a strictly positive
amount of noise per unit length by reusing the data.

**Proof.** For reference width $d>0$ use the [three peaks](knot-stein.md#three-peaks-force-a-movable-cut)
with block length $26d$ and peak height 12. Here $d$ is independent
of the actual floor. The success tests use only the path in their
own block and are independent, with a common lower probability
$p_d>0$. Call a width good if it lies in $[0.96d,1.04d]$.

Suppose every bin meeting the interior of a successful block in
positive length is good. Its first two windows cannot both contain
cuts. Such cuts would be between $7.375d$ and $7.625d$ apart.
Seven good widths are too short and eight are too long.

In the coordinates of the block let $x$ be a missed centre. Take the
left endpoint of the bin containing $x-1.1d$ and the right endpoint
of the bin containing $x+1.1d$. Each retained endpoint is between
$1.1d$ and $2.14d$ from $x$. All cut ordinates between them, including
the endpoints, have magnitude at most one in the centred path.
At most six bins contribute, giving fitted energy at most
$24/(0.96d)=25/d$. Replace all intermediate cuts by $x$. Both new
widths exceed the floor, and there were at least two bins before the
change. The price cannot increase. The new energy is at least
$2(12-2)^2/(3d)$, so the score improves by at least $1/d$
([§Free.Refit.improve§](../lean/HaarRisk/KnotRefitBlock.lean)).

The changes preserve all cuts in the other blocks. A bad bin of
length $l$ can meet at most $2+l/(26d)$ blocks. For the number
$S_L$ of successes [§Free.Refit.count§](../lean/HaarRisk/KnotRefitCount.lean)
therefore gives
$$
 26d S_L\le 26d^2 e_L+\sum_{l_I\ \mathrm{bad}}(l_I+52d).
$$
Set $g_z(l)=(l-z)^2(l+2z)/12$ and $G_z=\sum_I g_z(l_I)$.
For $0.98d<z<1.02d$ every bad width satisfies
$g_z(l)\ge d^2(l+2z)/30000$. Consequently
$$
 26d S_L\le M_d(e_L+G_z),\qquad
 M_d=\max(26d^2,2400000/d^2,3000).
$$
With $n=\lfloor L/(26d)\rfloor\ge1$, Chebyshev gives
$S_L\ge p_dn/2$ except with probability at most $4/(p_d^2n)$.
Since $L\le52dn$, this gives $e_L+G_z\ge p_d L/(4M_d)$.
At $z=d=6^{1/3}$ the [width identity](knot-tilt.md#what-to-measure)
is $G_z=B+m-r_*L$. Enlarge $A$ to absorb the exception probability
and integrate the bound on the good event.

### Unequal widths and spare length

**Theorem (Lean).** In the same setting, fix any compact
$K\subset(0,\infty)$. There are $c_K,A_K>0$ such that for $L\ge A_K$
the following inequalities hold simultaneously for every positive floor,
nonnegative price and feasible partition outside an exceptional set
of outer probability at most $A_K/L$.
$$
 \begin{aligned}
 G_z/L &\ge c_K-e_L/L &&\text{for all }z\in K,\\
 B/L-(L/m)^2/12 &\ge c_K-e_L/L &&\text{if }L/m\in K,\\
 1-m\delta/L &\ge c_K-e_L/L &&\text{if }\delta\in K .
 \end{aligned}
$$
See [§Free.Refit.compact§](../lean/HaarRisk/KnotRefitProb.lean) and
[§Free.Refit.holds_band§ and §Free.Refit.jensen_eq§](../lean/HaarRisk/KnotRefitWidth.lean).
No human has read this.

**Proof.** Use a finite cover by intervals $(0.98d,1.02d)$ and take
a union bound. The first inequality follows from the preceding count.
At $z=L/m$, $G_z=B-Lz^2/12$. When $\delta$ is in the interval,
a bad feasible width has $l>1.04d$ and $l+52d\le3000(l-\delta)$.
Summing $l-\delta$ gives the spare length $L-m\delta$.

The last bound matters when applying the [many-cut noise
comparison](knot-tilt.md#many-movable-knots-near-the-largest-count).
That result concerns small positive spare length per bin. Neither
argument locates its threshold relative to the typical penalised count.


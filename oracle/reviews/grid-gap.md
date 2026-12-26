# Review of the cluster replacement lemma

**Verdict.** I accept [grid-gap](../notes/grid-gap.md) as a deterministic
paper lemma. It does not require a probability estimate for selected
knots, and the number and lengths of bins removed can be arbitrary.
I checked the following points independently.

* Reciprocation on the stated height range bounds the variation within
  a subdivision by $C_0^2\nu\epsilon W\le C_0^2\epsilon b/n$.
  Monotonicity makes each subdivision's bins consecutive. Use half-open
  pieces and include the final end if needed. A crossing at a shared
  knot is assigned to any qualifying bin, so an outer endpoint causes
  no lost crossing.
* The definition of $l,r$ leaves no knot strictly between $l$ and
  $t-R$ or between $t+R$ and $r$. If $a_-$ is the first height on
  $[l,t]$, then $\int_l^t|a-a_-|\le\Delta R$. Replacing $a_-$ by the
  average costs at most another $\Delta R$ in that integral. The right
  side uses the last height. Integrating the derivative error from
  either outer end gives the sup norm estimate. In particular none of
  these costs grows with a long exterior bin.
* The grid spacing is $\nu$ in these coordinates. The closed candidate
  interval has length $d\ge\nu$ eventually and the shift is strictly
  within the empty margin. If $A,C$ are the left and right interpolated
  slopes of $Q_0$, the new slopes are $A(t-l)/(t-l+v)$ and
  $C(r-t)/(r-t-v)$. Both counts are positive and preserved. The
  differences $Q-Q_0$ at $t,t+v$ are exactly
  $-Av(t-l)/(t-l+v)$ and $-Cv$. The two outer triangles have total
  base $L-v$, yielding the claimed signed integral. Total variation
  of this difference is at most twice its maximum absolute value,
  since its middle piece is linear between two negative values.
* Integration by parts with $da$ on the open interval has zero
  boundary contribution. Its sign is negative in the objective,
  whereas the absolutely continuous target contributes
  $+(2/n)\int E g'(u/n)$. Thus the negative area yields a strict
  saving. Dividing the error bound by $vL/n$ leaves at most
  $C(1+\Delta R/v)(n\Delta/L+nv/(RL))+C\Delta R/v$.
  Choosing $D$ large before $\epsilon$ small makes this smaller than
  the saving constant uniformly. The argument uses only the original
  height bounds, with no requirement that competitors preserve them.
* For a margin specified in $y=nF(x)$ and upper density bound $M$,
  take $d=b^2/(4n\max(1,M))$. The ratio $d/\nu$ still diverges and
  the constants in the final comparison change by fixed factors.

**Optional improvement.** The scale $h^3$ is more than required for
grid rounding. Under the stated hypotheses, in the $u$ version one
can take $b=\max(2h^{5/2},Wh^5)$ instead. Then $d/\nu\ge1$ suffices
for a grid point in the closed shift interval, and $2d$ is still
strictly within the empty margin. All later inequalities are unchanged.
For the $y$ version multiply the new floor by $\sqrt{\max(1,M)}$.
This observation concerns this lemma alone.

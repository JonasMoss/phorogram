# `modes`

* **Question.** What do clear modes cost, when they are far apart or of very different size?
* **Factor.** The number of modes, from $2$ to $21$. In `valley`, the share of the mass that lies in a flat floor: how deep the valleys are.
* **Families.** `equal`: equal bumps with gaps between them, on a floor of height $0.1$. `widths`: bumps of equal mass whose widths vary tenfold. `masses`: bumps of equal width whose masses vary tenfold. `valley`: three unequal bumps on a floor of mass $0$ to $0.8$. `line`: normal modes, whose widths vary sixfold. `half-line`: gamma modes, whose widths grow with their places.
* **Held fixed.** On $[0,1]$ the gaps take a third of the length, and they are uneven, so no grid fits them.
* **Control.** `modes-floor-0` has valleys that go down to zero, and `modes-floor-0.8` has modes that are hardly there.
* **Range of $n$.** All. At $n=10^2$ a histogram has far fewer bins than the largest members have modes.
* **Expected.**
  * The limits do not see the number of modes, only $J$ ([Theorem 2.1](../../survey.md#2-the-oracle-before-the-data), **Lean** on $[0,1]$). $V_n$ is within 20 percent of its limit from $n\approx300$ to $3000$ on, so much earlier than for the faint modes of [`turns`](turns.md) (**Computer-assisted**: curves of this benchmark).
  * Equal bins lose where the widths differ: $E_n/V_n$ at $n=10^4$ is $1.8$ to $2.0$ for `widths`, against $1.3$ for `equal`.
  * A rule with one smoothness for all of $[0,1]$ has to choose between the narrow and the wide modes of `widths`.
* **Should lose.** Equal bins and pilots with one smoothness at `widths`. Rules with a strong price at `masses`, where the faintest mode has a tenth of the mass of the strongest. The taut string, a little at every turn.
* **Moves along.** $\Theta$ and $J$ grow with the number of modes. The gaps are flat, with mass up to $0.03$, and more in `valley`.

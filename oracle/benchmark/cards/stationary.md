# `stationary`

* **Question.** Does one point with $f'=0$ matter, if $f$ is not flat around it? This is a small check.
* **Factor.** The order $m$ of $|f-f(x_0)|\asymp|x-x_0|^m$ at $x_0=\frac1{\sqrt2}$: $2$, $4$ and $8$. Order $1$ is the control. Within $\frac14$ of $x_0$ the slope is proportional to $|x-x_0|^{m-1}$, and beyond that it is constant.
* **Families.** `inflection`: $f$ rises on both sides. `peak`: $f$ has its top at $x_0$. At an inflection, order $2$ means that $f'$ has a corner at $x_0$.
* **Held fixed.** $\Theta=0.96$, so $s_n$ is the same within a family. $f>0$ everywhere.
* **Control.** A straight line (`ramp-s9.6` of `onset`), and a tent with its corner at $x_0$. They have the same $\Theta$.
* **Range of $n$.** From $10^3$.
* **Expected.** A zero of $f'$ changes no limit: [Theorem 2.1](../../survey.md#2-the-oracle-before-the-data) and [Theorem 3.1](../../survey.md#3-the-oracle-after-the-data) hold for every density in $H^1$ (**Lean**). The approach to the limit is a little slower for the inflections. At $n=10^4$ the ratio $V_n/(0.8255Jn^{-2/3})$ is $0.94$ for the line and $0.92$, $0.91$, $0.89$ for orders $2$, $4$, $8$.
  For the peaks it is $0.88$ for all three orders, and $0.87$ for the tent. At $n=10^6$ all are within 2 percent of each other (**Computer-assisted**: curves of this benchmark).
* **Should lose.** Equal bins, but only through $F$. Rules with a pilot for $f'$ may make the bin around $x_0$ too long. How much that costs is not known here.
* **Moves along.** $F$, from $1.01$ to $1.14$, $1.35$ and $1.56$. The same happens with a flat piece, where $F\ge(1-q)^{-2/3}$. Order $8$ has the $F$ of a flat mass of $0.49$. $J$ falls from $0.94$ to $0.78$. Peaks have one turn, so compare them with the tent and not with the line.

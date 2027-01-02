# `flat`

* **Question.** What does a rule pay where the density has no slope? One bin is enough there, so each cut is a false one.
* **Factor.** Arm 1: the flat mass $q=P(f'(X)=0)$, at $0.05,0.25,0.5,0.75,0.9,0.97$. Arm 2: $q=1$, and the factor is the number of flat pieces, $1,2,4,8,16,32$.
* **Families.** Arm 1, in $H^1$. `rise`: two plateaus joined by one slope. `mesas`: five plateaus joined by four slopes, up and down. Arm 2, with jumps and $J=0$. `blocks`: heights $\frac12$ and $\frac32$ in turn, before scaling. `stairs`: equal steps with a fixed total rise from $0.4$ to $1.6$.
  All pieces have different widths, and no cut is dyadic.
* **Held fixed.** $\Theta=0.4$ in `rise` and $1$ in `mesas`. Two dials, the width and the height of the slopes, are solved for $q$ and $\Theta$. The shares of the plateaus in the flat width are fixed.
* **Control.** $F$ has to move, since $F\ge(1-q)^{-2/3}$ by Hölder's inequality. So three `tilted` densities have the same $F$ and $\Theta$ as `rise` at $q=0.5,0.75,0.9$, but gentle slopes in place of the plateaus and $q=0$. Half of their natural lengths lie on the gentle parts. A loss that is due to $F$ shows in both, one that is due to false cuts only in `rise`.
  The uniform density is the first level of arm 2.
* **Range of $n$.** Arm 1: from $10^3$. The gentle slopes of the control show only from about $10^4$. Arm 2: all $n$. Compare losses times $n$ there, not ratios to a limit.
* **Expected.**
  * Flat pieces cost the best bins fixed before the data nothing in the limit, and equal bins lose the factor $F$ ([Theorem 2.1](../../survey.md#2-the-oracle-before-the-data), **Lean**). Here $F$ is at most 2 percent above $(1-q)^{-2/3}$, so it runs from $1.04$ to $10.6$. At $n=10^6$ all $E_n/V_n$ are within 4 percent of $F$.
  * A least width $cn^{-1/3}$ with a fixed price $\lambda$ per bin adds $\frac{\mathcal C(0,\lambda)}cq$ to the limit, in proportion to $q$ ([entry](../../entries/width-and-price.md#1-width-of-order-n-13), **Lean**, for $H^1$, so not for arm 2 beyond the uniform density).
  * The taut string pays nothing extra for plateaus in the limit ([Theorem 5.5](../../survey.md#a-price-on-turns-the-taut-string), **Lean**, for arm 1).
  * In arm 2 the partition with an edge at each jump has mean loss $\frac1n(\sum_ia_i-\int f^2)$ with the heights $a_i$. $V_n$ equals it from $n=316$ on for 32 blocks, and from $n=10^5$ on for 32 stairs (**Computer-assisted**: curves of this benchmark). Before that many stairs look like a slope.
  * For the uniform density the best partition for the sample has loss zero, in many ways ([Theorem 9.4](../../survey.md#five-limits), **Lean**).
* **Should lose.** Least width with a low price, AIC, and every rule that uses about $n^{1/3}$ bins whatever it sees. Equal bins in arm 2, where $E_n/V_n$ is above $100$ at $n=10^6$ for all `blocks`.
* **Moves along.** $F$, as said. $J$ stays between $0.92$ and $1$ in `mesas`, but grows from $0.40$ to $0.52$ in `rise`. $B$ falls from $0.62$ to $0.11$ and from $0.97$ to $0.17$. $u$ falls to $0.68$ at $q=0.97$. In `blocks` each jump but one is also a turn. In `stairs` there is no turn.

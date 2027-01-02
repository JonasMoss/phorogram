# `turns`

* **Question.** What does each change of direction cost?
* **Factor.** The number of turns: $1,2,4,\dots,32$, and $64$ for the wave.
* **Families.** `zigzag`: two slopes $\pm s$ in turn, with sharp corners. `wave`: $1-a\cos$, with round turns, where the natural length is long.
* **Held fixed.** $\Theta=1.5$, so there are $S_n=1.5\,n^{1/3}$ natural lengths at every level. The swings are about as high as $1/$turns. $F$ is $1.00$ to $1.02$ for the zigzag and $1.11$ to $1.12$ for the wave. Corners are never at dyadic points.
* **Control.** `updown-t0`, a straight line with the same $\Theta$.
* **Near misses.** `endless-2` and `endless-3` are in $H^1$ but have infinitely many turns: corners at $\frac1k$, and swings of order $k^{-2}$ and $k^{-3}$. Theorem 5.5 on the taut string needs finitely many.
* **Range of $n$.** One bin is best as long as a monotone piece has fewer than two to three natural lengths. So $32$ turns show from $n=10^5$ on for the wave and from $3\cdot10^5$ for the zigzag, and $64$ only at $10^6$. A zigzag with $64$ turns cannot be told from the uniform density up to $n=10^6$ and was left out. At small $n$ many turns are a test for false cuts.
* **Expected.**
  * The limits do not see the number of turns: $0.8255J$ for the best bins fixed before the data ([Theorem 2.1](../../survey.md#2-the-oracle-before-the-data), **Lean**), and $GJ$ with $G\approx0.664$ for the taut string ([Theorem 5.5](../../survey.md#a-price-on-turns-the-taut-string), **Lean**).
  * They come later with each turn. $V_n$ is within 20 percent of its limit from $s_n\approx5$ to $11$ on, where $s_n$ is the number of natural lengths per monotone piece. That is $n=10^3$ to $3\cdot10^3$ for one or two turns and $3\cdot10^5$ for $16$ (**Computer-assisted**: curves of this benchmark).
  * Equal bins lose most just after the turns appear: up to $1.4\,V_n$ for the zigzag and $1.6\,V_n$ for the wave, though $F$ is near $1$ (**Computer-assisted**).
  * The taut string pays at each turn, because its bin there is longer than a natural length. At a smooth mode this has a share of order $n^{-1/6}$ of the loss ([entry](../../entries/taut-string.md#5-at-real-sample-sizes), **Simulation**). At a sharp corner the share should fall more slowly, like $n^{-1/12}$ (**Conjecture**, from a count of scales).
* **Should lose.** The taut string, more with each turn. CART and every greedy tree that stops at the first useless cut: the best single cut removes $76$ percent of the bias of one bin at one turn, $12$ percent at $8$ and $1.4$ percent at $64$.
* **Moves along.** $J$ grows from $1.42$ to $1.50$, $u$ from $0.89$ to $1$, and $\rho$ falls from $1.06$ to $1$. The control has $J=1.36$ and $\rho=1.13$. $\min f$ grows from $0.28$ to $0.98$.

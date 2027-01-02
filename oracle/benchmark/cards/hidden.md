# `hidden`

* **Question.** A rule first estimates $f$ by a smooth pilot and then takes the best bins for the pilot. What if the pilot misses something that a good histogram would see?
* **Factor.** The width $w$ of one bend of a local ripple, in natural lengths of the background at $n=10^5$: $1,1.8,3.2,5.6,10$, and $1,1.4,2,2.8,4$.
* **Families.** `pair`: one bend up and one down. `train`: six bends, each of them fainter. Both are a sine times a squared cosine on the line `ramp-s9.6`, centred at $\frac1{\sqrt2}$. They add no mass, and $f'$ is continuous. Waves that fill the whole interval are in [`waves`](waves.md).
* **Held fixed.** The background, and the integrated square of the ripple, $7.2\cdot10^{-4}$. That is twice the limit loss of the background at $n=10^5$, so somebody who knows the shape would find all of them about equally easy to detect.
* **Control.** The background alone. A good rule cuts nothing extra there.
* **Range of $n$.** $10^5$ and $10^6$. At $n=10^4$ even the best histogram gains little from the narrow ripples.
* **Expected.**
  * In the limit every ripple is found: the [spline pilot of Theorem 4.2](../../survey.md#4-a-pilot-picks) reaches the constant of the best partition for each fixed $f\in H^1$ (**Lean**). No rule does so at all $f$ at once ([Theorem 4.3](../../survey.md#what-is-impossible), **Lean**). Its proof uses small waves about as long as a natural length.
  * At $n=10^5$ that pilot may have at most $32$ cells, of width $0.031$, and the narrowest bends have $0.024$. For $w=1$ its mean squared error is least with *one* cell, in both families: it does not see the ripple. Its error is then $1.7$ and $1.6$ times $V_n$. For $w=10$ it takes $8$ cells, and the error is $0.36\,V_n$ (**Computer-assisted**: exact mean errors with $f$ known, `python3 cards.py hidden`).
  * At $n=10^5$ the best partition for the background alone costs $2.8$, $2.7$, $1.8$, $1.3$ and $1.1$ times $V_n$ for the pair, and $2.6$ down to $1.3$ for the train. This is the price of missing the ripple (**Computer-assisted**). Wide ripples cost little, since bins that are right for the line follow them anyway.
* **Should lose.** Pilots with one smoothness everywhere, such as our spline rule, at $w\le2$ and $n\approx10^5$. Trees and other rules that look at the data locally should win there.
* **Moves along.** $F$ falls from $2.3$ to $1.1$ for the pair and from $1.8$ to $1.1$ for the train, because a narrow ripple is steep. So equal bins lose too, and a comparison with them is no test of a pilot. $J$ falls from $1.21$ to $0.91$ and from $1.32$ to $1.05$. There are $4$ to $8$ turns, and none for the pair at $w=10$.

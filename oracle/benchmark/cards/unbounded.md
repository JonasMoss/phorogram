# `unbounded`

* **Question.** Do the answers of six other problems hold on $[0,\infty)$ and $\mathbb R$? See the cards of [`onset`](onset.md) and the others for each question.
* **Factor.** That of the problem which the series names. Our limit for the oracle holds on these domains for $H^1$ and bounded variation ([`unbounded`](../../entries/attainment.md#5-tails-and-jumps)), and each density here is in one of them.

| Series | Levels | Families |
|:--|:--|:--|
| `equal-vs-free` | $F=1.5,2,3,5,8$ | `peak`: a narrow normal part on the shoulder of a wide one. `drop`: two exponential parts from $0$, monotone. `lognormal`: $F=3$ and $8$ |
| `onset` | $s_n=23$ and $30$ at $n=1000$ | $3(1-x)^2$ and the exponential density |
| `turns` | $1,3,7,15,31$ on the line, $2,6,14,30$ on the half-line | bumps $3$ standard deviations apart, of equal or falling mass |
| `flat` | $q=\frac14,\frac12,\frac34,0.9,0.97$ | `mesa`: flat from $0$ on, then half a normal density. `roof`: flat in the middle, exponential tails, $q=\frac12,0.9$ |
| `jumps` | $2,4,8,16$ on the line, $1,3,9$ on the half-line | blocks of one height on a normal and an exponential density |
| `stationary` | order $2,4,8$ of the level point | `peak`: $e^{-\lvert x\rvert^m}$. `terrace`: a level point inside a fall |

* **Held fixed.** $J=0.5$ for all, by the scale. So all have the same limit. In `turns` $F$ is $1.12$ to $1.19$.
* **Control.** The normal and the exponential density for $F$, a sharp peak and a straight fall for `stationary`, $q=0$ for `flat`.
* **Range of $n$.** All. For the larger $F$ and the jumps from $10^4$ on.
* **Expected.** The limit of free bins fixed before the data is a **Conjecture** here ([sketch](../../entries/oracle-loss.md#open)). All numbers are **Computer-assisted**, from the curves.
  * *All.* $V_n/(0.8255Jn^{-2/3})$ is $0.949$ to $0.996$ at $n=10^6$. This supports the conjecture.
  * *`equal-vs-free`.* By the conjecture and the known limit of [equal bins](../../survey.md#2-the-oracle-before-the-data), $E_n/V_n\to F$. At $10^4$ it is within 9 percent of $F$ for `peak` and `drop`, except $7.1$ for `drop` at $F=8$. The lognormal density with $F=8$ has $2.3$ at $10^4$ and $7.0$ at $10^6$: its steep part has little mass.
  * *`turns`.* The onset goes from $10^3$ with one turn to $3\cdot10^4$ with 31.
  * *`flat`.* $F=F_0(1-q)^{-2/3}$ exactly, where $F_0$ belongs to the tails alone: $1.36$ to $11.6$. Free bins take one bin for the flat piece.
  * *`jumps`.* $V_n$ does not notice from $n=10^5$ on. With 16 jumps it is $1.9$ times the limit at $n=100$. Typical equal bins lose more with more jumps: $E_n/V_n=6.4,9.1,13,19$ at $n=10^6$. On the half-line the best single width keeps $1.3$ with one jump and has $1.9$ and $7.9$ with $3$ and $9$.
  * *`stationary`.* Free bins change by less than 3 percent from $n=10^4$ on. Equal bins do change, because $F$ grows with the order, from $1.06$ to $2.3$ in `peak` and from $1.03$ to $1.28$ in `terrace`.
* **Should lose.** Equal bins in `equal-vs-free`, `flat` and `jumps`. Rules with a Gaussian kernel pilot in `jumps`. The taut string in `turns`.
* **Moves along.** $\Theta$ in `turns`, $3.7$ to $7.0$, and in `flat`, $2.1$ to $0.7$.
* **What cannot be asked here.** Small $s_n$ with one monotone piece and $F$ near $1$. A flat density needs a bounded domain. Here $f$ has to fall to zero. If $F=1$ and $f$ is monotone and continuous on $[0,\infty)$, then $\sqrt f$ is a line that ends at zero, so $f$ is $3(1-x)^2$ rescaled and $\Theta=12^{1/3}$. So `onset` has two densities and no dial.

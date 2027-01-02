# `natural`

* **Question.** Do the results of the other problems say anything about shapes that one meets in data?
* **Factor.** None. This problem is a check, not an experiment.
* **Families.**
  * `on [0,1]`, `half-line`, `line`: 42 shapes, each written down with one kind of data in mind: shares, exam scores with a pass mark, $p$-values, times of day, ages, grey levels. Incomes, waiting times, reaction times, prices that sit on round numbers, rain. Heights, returns, errors with outliers, galaxies. **They are made up.** No data were fitted, and the names say only what the shape is like.
  * `drawn`: 28 mixtures of $2$, $4$, $7$ or $12$ normal (or, on $[0,\infty)$, gamma) curves with random places, widths and masses, from fixed seeds. They were taken as they came. So nobody chose how they look, and the law they come from is stated in [`series/natural.py`](../series/natural.py).
* **Held fixed.** Nothing.
* **Control.** None.
* **Range of $n$.** All. $n=10^2$ to $10^4$ matters most here.
* **Expected.** The limit theorems for the class that each density belongs to. Most are smooth. `threshold`, `minimum wage` and `reaction` have a jump. `pvalues`, `pvalues few`, `bathtub`, `gaps`, `rain` and `lifetime` have poles, `bathtub` at both ends. For `rain`, on $[0,\infty)$ with $\beta=0.35$, we have no limit theorem.
  Equal bins lose little at most of the smooth ones: the median of $E_n/V_n$ at $n=10^4$ is $1.4$. It is largest where there are several scales: $2.6$ for `price` and $3.2$ for `files`. With a pole or a jump it is $1.3$ to $4.5$ at $n=10^4$ and up to $10.5$ at $n=10^6$ (**Computer-assisted**: curves of this benchmark).
* **Should lose.** None by design.
* **Use.** Give the results for each density, or the mean over `drawn`, which is an estimate for a stated law. A mean over the shapes that we made up has no meaning beyond this list.
* **Moves along.** Everything.

# Review of the entry on a fixed number of fitted bins

*Written by an AI agent that did not write the entry. No human has read this.*

Read: [the entry](../entries/fixed-bins.md) as of commit `cb37698e`. Every linked Lean theorem was compared with the text by reading its statement and the definitions that decide its meaning. No Lean file was built, and no Lean proof was read. Theorems 2, 3 and 5 and the paragraph on the regular case were compared with the statements in the [note](../note/fixed-bin/README.md) and the PDFs, not proved again.

## Verdict

No theorem was wrong, and no text said more than Lean under a Lean mark. Some definitions were missing or did not fit together. They are corrected in the entry.

## Corrected

1. *The fit.* It was defined as a minimizer of $D$ with $f$ replaced by the empirical distribution. But $D$ contains $\int\phi(f)$, which has no meaning for an empirical distribution. The fit is now defined by the training score $\sum_i(t_i-t_{i-1})\phi(\hat a_i)$.
2. *The training score* was used in the answer and in Theorem 1 but never defined. Here a higher score is better. In the entry on the [number of bins](../entries/bin-number.md) and in the survey a lower one is better. The entry now says so.
3. *Target.* The setting did not say over which cuts the minimum is taken. Theorem 1 uses cuts with a least width, and the other theorems use all cuts.
4. *Missing marks.* The existence of a target, and the factor four between the gap and the extra loss, are both in Lean but had no mark.
5. *Terms without a definition:* $H^1[0,1]$, the KMT coupling, and $\omega(d)$ when no cuts are at distance $d$.
6. *Hindsight.* The text did not say that the heights come from the sample.
7. *Open.* It said that the survey needs only Theorem 1. The survey also cites `hindsight_cuts`. The list of what is not in Lean left out the exponents for smooth densities and the paragraph on how common the regular case is.

## Compared with Lean

| Statement | Lean | Result |
|:--|:--|:--|
| Where a target cuts, existence | `square_cuts`, `log_cuts`, `exists_square`, `exists_log` | Agree |
| Theorem 1, both losses | `square_law`, `likelihood_law` | Agree, with the sign and the size of $c_j$ |
| When the hypotheses hold, example | `tilt_best'`, `line_factor_four_log`, `half_law` | Agree |
| One flat direction | `square_flat`, `log_flat` | Agree. Lean asks for $k\ge2$ for likelihood, as the entry does throughout |
| Theorem 4 | `population_maxima`, `two_rates`, `argmax_laws`, `fixed_argmax_laws`, `counterexample`, `exists_fitsWidths` | Agree. In Lean a tie in the distance goes to $\frac12$, and conditioning is replaced by the full law at sample sizes where $S_n=s$ has probability zero |
| Link to many bins | `linear_cuts`, `one_cut`, `two_bins`, `best_loss_limit`, `fixed_loss`, `hindsight_cuts` | Agree |

## Formulas derived or computed again

* For the linear density: $D$, $Q$, $|c_j|$, the process after division by $\frac{2|b|}k$, and the factor $f^{2/3}|b|^{-1/3}$.
* In the example: the loss $\frac1{48}$, the limits $\frac V2$ and $\frac{V^2}4$. The two definitions of $V$ have the same law, since $-W$ has the law of $W$.
* $d_n\asymp n^{-1/(2m-1)}$, the rate $(\log n)^{-1/\gamma}$, and the exponents $\frac13,\frac17,\frac1{11}$.
* In Theorem 4: $c_1$ and the map $a'(s)$ agree with `slope` and `tangent` in Lean. Numerically, the density lies between $0.548$ and $1.484$ and increases on a grid of 2001 points. At $\frac12$ the first three derivatives of the loss vanish and the fourth is $0.0385$. At $\frac{11}{20}$ the second is $8.2\cdot10^{-6}$. So the cube-root law there can only be seen at very large $n$.

## Still open

* The reports on Theorem 2 and on Theorem 5 were not kept, see finding 6 of the [report on Notes I to V](fixed-bin-referee.md). Their proofs were not refereed again here.
* The comparison with earlier papers was not checked again.

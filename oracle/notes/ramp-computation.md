# Computing the ramp oracle

**On hold · [Issue #16](https://github.com/JonasMoss/phorogram/issues/16).** These are AI-written research notes and prototype solvers. The new proofs await independent review. The existing [Lean result on almost-sure uniqueness](unique.md) is separate.

## The question

We know the density $f(x)=2x$ on $[0,1]$ and see $n$ distinct observations in the interior. Each bin has height equal to its share of observations divided by its width. Where should we put the bin edges to minimize the integrated squared error $L_* = \min_H \int_0^1 (H(x)-2x)^2\,dx$?

An observation on a cut can count on either side. We count only occupied bins. Among optimal histograms the smallest count is $m^-$ and the largest is $m^+$. The ordered list of counts inside the occupied bins is the *composition*.

## One example worth remembering

Take the observations $1/5$ and $7/12$. The following histograms both have the minimum loss $11/60$. Each is zero before its first occupied bin.

| Composition | Occupied intervals | Heights |
|---|---|---|
| $(2)$ | $[1/5,1]$ | $5/4$ |
| $(1,1)$ | $[1/12,7/12)$ and $[7/12,1]$ | $1$ and $6/5$ |

Thus $m^-=1$ and $m^+=2$. Even with rational data, waiting for one count to win can run forever. Almost-sure uniqueness allows exceptional samples like this one.

## What the drafts propose

1. **Finding the placements.** There are $2^{n-1}$ compositions. Between cuts fixed at observations, one number determines the widths once we know the composition. Working backwards, a shorter feasible bin would split a longer one and improve the fit. A bound on that improvement lets us try only polynomially many values of the number and recover a list of candidate runs. We then solve for the actual cuts. [Derivation and rounding bounds](ramp-runs.md).
2. **Computing the loss versus deciding ties.** For rational input, the draft gives a feasible histogram within $2^{-b}$ of the optimum in time polynomial in input length and $b$. Exact comparisons can require much more work. The count calculation can skip stretches where all remaining paths have the same count. [Exact decision bounds and the rational tie](ramp-decisions.md).
3. **Why random samples might be easier.** If two compositions nearly tie, moving one observation should reveal the difference in their slopes. The proposed probability bound on small loss gaps gives expected polynomial time for the exact composition under independent bounded-density sampling, given efficient access to increasingly precise observations. [Gap proof and input assumptions](ramp-gap.md).

**The open question is whether the exact count decisions take polynomial bit time on every rational sample.** Neither the average-case argument nor the cost of printing large algebraic numbers settles this. If the project resumes, check the candidate proof first. Both later arguments depend on it.

## Reproduce the checks

From `oracle/sim`, the first two commands need only Python's standard library. The second should print `Inconclusive` on the tie.

```sh
python ramp_cert.py --bits 40 1/4 3/4
python ramp_gap.py 1/5 7/12
```

The exact solver and unit tests use `z3-solver` (tested with 5.5.0). The last command uses SciPy for a separate floating-point comparison.

```sh
python ramp_cert.py 1/5 7/12
python -m unittest test_ramp_gap test_ramp_cert -v
python ramp_runs.py --check
```

At handoff, 11 tests passed and the numerical search agreed with exhaustive run enumeration on 42 small samples. The searches share a reconstruction routine. These checks exercise examples and do not verify the complexity proofs.

# The taut string histogram: plan

*Plan by an AI agent.* Definitions: [Basic.lean](Basic.lean). The paper proof is [taut-string-limit.md](../../notes/taut-string-limit.md), cited by its section and lemma numbers.

## Targets

**(A) `string_exists`, `string_unique`.** For distinct observations in $(0,1)$ and $\varepsilon>1/n$ there are `B, v` with `IsString X ε B v`. The path is unique, and so are `B` and `v` on `B`. (In a wide tube the string is the line.)

**(B) `string_minimizes`.** For a string and every $g$ of bounded variation on $[0,1]$ put $J(g)=\frac12\int g^2-\frac1n\sum_ig(X_i)+\varepsilon\operatorname{TV}(g)$, where the value of $g$ at a jump is the larger of its limits. Then $J(g)\ge J(s)+\frac12\int(g-s)^2$, where $s$ is the slope with the same rule at jumps. So the string is the total variation penalized least squares fit.

**(C) `taut_string_risk`.** There is $G>0$ such that for every `H1Density f` with `PiecewiseMonotone f`, every `ε` with `Radius ε`, and all `B n X`, `v n X` that are strings for almost every sample when $n$ is large:
$$n^{2/3}\,\mathbb E\int_0^1(\texttt{tautHist}-f)^2\to G\cdot\texttt{roughness f},$$
with the loss almost everywhere measurable and eventually integrable. The same for the slope `stepFn B v`.

**(D) `chernoff_constant`.** $G=4^{2/3}\operatorname{Var}\arg\max(W(t)-t^2)$ for every two-sided Brownian motion $W$ (two independent `IsBrownianReal` processes). The mathlib of this repository defines Brownian motion but does not construct it, so the process is a hypothesis.

## Pieces

**T1. The string (`Tube.lean`, `Shape.lean`, `Penalty.lean`, `Exists.lean`).** Deterministic. Targets (A) and (B). Section 3: (2), Lemmas 2 and 3 as inequalities for a fixed sample in terms of $R$ and $R_h$ from `NoiseDefs.lean`. Then section 6 for a fixed sample: $h-s=k\varepsilon/|I|$ and cases (A) to (C).

**T2. Noise (`NoiseDefs.lean`, `Noise.lean`, `Dense.lean`).** No string here.

* `NoiseDefs.lean` first, since T1 uses it: $D_\ell(x)$, $R(x)$ and $R_h(x)$ of section 2 as suprema, for intervals with any kind of ends, with inequality (1).
* (N) for every even $p$: do `fixed_sample_max4` and `window_pairs` of `SharpRisk/Window.lean` with a general power (`Tube.momentBound C A k` has a general $k$).
* Lemma 1, for the moments that the note uses: $\mathbb ER(x)^p$ and $\mathbb ER_h(x)^p$ for $p=2,4$, and $\mathbb E\sup_xR$ and $\mathbb E\sup_xR_{n^{-1/3}}$ of order $o(n^{-1/6})$. The last two need (N) with some fixed large $p$ only.
* Short windows, (S): the number of $m$-tuples of observations in an interval of length $\ell$ has mean at most $\binom nm(2B\ell)^{m-1}$. This gives the bounds for windows below $1/n$, on a rare event.

**T3. The limit at a point (`Majorant.lean`, `Crossing.lean`, `Limit.lean`, `Chernoff.lean`).** No string here. Section 5, step 5. Let $\theta=-f'(x)>0$, $f(x)>0$, $T=n^{1/3}$. By the switch relation the slope at $x$ of the least concave majorant of $F_n$ on $[x-K/T,x+K/T]$ exceeds $f(x)+a/T$ iff
$$\sup_{0<t\le K}\big(F_n(x+t/T)-ct/T\big)>\sup_{-K\le t\le0}\big(F_n(x+t/T)-ct/T\big),\qquad c=f(x)+a/T .$$
So only two suprema are needed. Replace them by maxima over a grid of width $\delta$. The error is small in probability by `window_pairs`, and the maxima are continuous functions of finitely many counts, which are asymptotically normal (`charFun_row` in `SharpRisk/Weak.lean`; `GridStep.lean` and `BlockLimit.lean` do this for the oracle). The limit has no atom at a tie, because the first increment after $0$ is normal and independent of the rest. Result: a function $p$ with
$$\lim_{K\to\infty}\limsup_n\big|P(\text{slope}>f(x)+a/T)-p\big(a/(4f(x)\theta)^{1/3}\big)\big|=0,$$
$p$ nonincreasing, $p(-u)=1-p(u)$ and $\int_0^\infty u\,p(u)\,du<\infty$. Then $G=4^{2/3}\int_0^\infty4u\,p(u)\,du$. Also (D).

**Second round.** Section 4, step 2 of section 5 (no upper vertices near), and the assembly. These need T1 and T2.

## Work

| Files | Owner |
|---|---|
| `Tube.lean`, `Shape.lean`, `Penalty.lean`, `Exists.lean` | T1 |
| `NoiseDefs.lean`, `Noise.lean`, `Dense.lean` | T2 |
| `Majorant.lean`, `Crossing.lean`, `Limit.lean`, `Chernoff.lean` | T3 |

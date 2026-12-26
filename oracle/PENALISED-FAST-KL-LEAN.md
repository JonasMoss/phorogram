# Infinite expected forward KL for unsmoothed fits

[FastKL.lean](lean/Penalised/FastKL.lean) proves the following in
OracleCount.Penalised.Extreme.Fast using Mathlib's extended-valued
InformationTheory.klDiv.

## Theorem

Fix any fitting power $\alpha\ge 0$. Under the
[fast-width selection assumptions](PENALISED-SELECTION-LEAN.md),
every sequence of one-unit empirical near-maximizers satisfies, for
all sufficiently large $n$,
$$
\mathbb E_f\,\mathrm{KL}(P_f\Vert P_{\widehat f_n})=+\infty.
$$
Here $\widehat f_n$ uses the ordinary, unsmoothed bin heights.
The conclusion holds even for an exact maximizer if one exists.
The Lean theorem eventual_infinite_kl only needs Dens, positive lower
and finite upper bounds on interval means (Slopes), Dense, Margin and
FittedRows. It does not use the model's geometry or matching partition
assumptions. For an arbitrary selection even the lower integral is infinite.

## The finite-sample obstruction

Write $p$ for the full coefficient multiplying the empirical penalty.
The theorem infinite_kl applies whenever $n>0$, $0<w\le 1/2$, $p\ge0$ and
$$
p+1<n\,\phi_\alpha(2)/2.
$$
The gain $\phi_\alpha(2)/2$ equals $2\log 2$ at zero and
$2(2^\alpha-1)/(\alpha(1+\alpha))$ at positive powers.

Consider the event that all observations lie in $[0,w)$. Its probability
is $P_f([0,w))^n\ge(aw)^n>0$, where $a$ is the lower bound on interval
means. The first bin of every admissible partition contains the whole
sample. A partition with no empty bins must therefore be the single
unit interval, whose score is zero.

The two equal halves have heights $2$ and $0$. Their total penalty weight
is one at power zero and zero at positive powers. Thus their score is at
least $n\phi_\alpha(2)/2-p>1$. Every one-unit near-maximizer must leave
an empty bin. The bin has positive true probability and zero fitted
probability, so absolute continuity fails. Integrating infinity on this
measurable event proves the claim independently of tie breaking.

In the fast-width regime $p=(1+b_n)L_n$, $L_n/n=1/d_n^3\to0$ and
$w_n\to0$. This gives the finite-sample inequalities eventually.

## Relation to the other limits

[Mixing in uniform mass](PENALISED-SMOOTH-KL-LEAN.md) with weight $1/n$
after fitting restores the sharp limit in expectation.

The [probability limit](PENALISED-FAST-TRANSFER-LEAN.md) remains valid
because the probability of any empty bin vanishes. The
[expected squared error](PENALISED-EXPECTATION-LEAN.md) remains finite
because squared error tolerates zero fitted heights. The KL proof uses
the actual divergence between measures, avoiding the real-valued
convention for the logarithm at zero.

Run the following checks from the repository root.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedFastKLCheck.lean
~~~

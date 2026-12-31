# One formula for the oracles

*Written by an AI agent. No human has read this. A draft for [the entry on the oracle](../entries/oracle-loss.md), whose notation it uses.*

## The proposal

All the oracles in the entry know $f$. They differ in what they are not allowed to do. Each restriction gives **one curve** in the local model: the least
cost $\psi(r)$ per natural length, when there are $r$ bins, or allowed edges, per natural length. The loss is then
$$n^{2/3}L\approx\int_0^1\theta f\,\psi(r(x))\,dx,\qquad\theta=\Bigl(\frac{f'^2}f\Bigr)^{1/3}.\tag{1}$$
Here $\theta n^{1/3}$ is the number of natural lengths per unit of $x$, and $f$ is what each of them weighs. If the density of the edges is $\rho$ and there are $\lambda n^{1/3}$ of them, then $r=\lambda\rho/\theta$.
Note that $\theta f=(f|f'|)^{2/3}$.

| Oracle | Must fix before the data | Curve | Least value | Excess for large $r$ |
|:--|:--|:--|:--|:--|
| Kogure | the bins | $r+\frac1{12r^2}$ | $r_*\approx0.826$, at $r=6^{-1/3}$ | none, more bins cost more |
| Menu | the allowed edges | $\varphi(r)$ | $C$, as $r\to\infty$ | $c\,r^{-1/2}$ |
| Budget | the number of bins | $E(r)$ | $C$, as $r\to\infty$ | of order $r^{-5}$ |
| Free | nothing | | $C\approx0.220$ | |

For few bins, all three curves are close to $\frac1{12r^2}$: only bias matters, and seeing the data does not help. They are drawn in [the figure of the entry](../entries/oracle-loss.md#the-answer).

## One inequality gives all the placements

**Lemma** (Paper, a few lines). *Let $p>0$. Among all $\rho\ge0$ with $\int\rho=1$, the least value of $\int\theta f\,r^{-p}$ with $r=\lambda\rho/\theta$ is*
$$\lambda^{-p}\Bigl(\int\theta f^{1/(1+p)}\Bigr)^{1+p},\qquad\text{at}\quad\rho\propto\theta f^{1/(1+p)}=|f'|^{2/3}f^{\frac1{1+p}-\frac13},$$
*if the integral is finite and positive.*

*Proof.* Hölder's inequality with the exponents $1+p$ and $(1+p)/p$ gives
$\int\theta f^{1/(1+p)}=\int(\theta fr^{-p})^{1/(1+p)}(\theta r)^{p/(1+p)}\le\bigl(\int\theta fr^{-p}\bigr)^{1/(1+p)}\lambda^{p/(1+p)}$, since $\int\theta r=\lambda$. Equality holds when $r\propto f^{1/(1+p)}$. $\square$

The placement theorems of the entry are this lemma with different powers:

| Situation | $p$ | Density of the edges | Excess, or loss for few bins | In the entry |
|:--|--:|:--|:--|:--|
| Few bins, any oracle | $2$ | $\lvert f'\rvert^{2/3}$ | $\frac1{12\lambda^2}\bigl(\int\lvert f'\rvert^{2/3}\bigr)^3$ | "Very few bins", Lean |
| Long menu | $\frac12$ | $\lvert f'\rvert^{2/3}f^{1/3}$ | $c\,\lambda^{-1/2}J^{3/2}$ | Theorem 7, Lean |
| Large budget of bins | $5$ | $\lvert f'\rvert^{2/3}f^{-1/6}$ | $\frac{5^5}{6^6}c_P^6\,\lambda^{-5}Q^6$ | Theorem 4, Lean |
| Kogure, no limit on the number | | $\lvert f'\rvert^{2/3}f^{-1/3}$ | | $r=6^{-1/3}$ everywhere |

In the last row nothing is scarce, so each place uses the same best $r$ and $\rho\propto\theta$. This is also the limit $p\to\infty$ of the others. The [script](one_formula.py) checks the first three for $f=2x$.

**So the power of $f$ says how quickly extra edges stop being useful.** Edges of a menu stay useful for long ($p=\frac12$), and are best spent where $f$ is large, since the loss weighs more there. Extra bins stop being useful
almost at once ($p=5$), so every place gets about as many as it can use.

## What hindsight buys, step by step

All at Kogure's number of bins, $r=6^{-1/3}\approx0.55$, until the last row.

| What may be done after seeing the data | Cost per natural length | |
|:--|--:|:--|
| Nothing | 0.826 | exact |
| Drop some of the edges | 0.76 | Simulation, [placement](../notes/placement.md#1-placement) |
| Move the edges freely, same number of bins | about 0.41 | Simulation, between the rows of [this table](../notes/string-budget.md#4-the-trade-off-curve) |
| Also use more bins | 0.220 | Simulation |

Most of the gain comes from moving edges. Permission to drop them is worth little when there are few.

## Kogure's bins as a menu

*Is Kogure's density also the best one for a short menu?* If $\varphi$ is differentiable with $\varphi'\ne0$ at the $r$ in question, no, for every $f$ that is not uniform. The best menu of any length satisfies $-f\varphi'(r)=\mu$ for a constant $\mu$
([note](../notes/placement.md#1-placement)), and Kogure's bins have the same $r$ everywhere, so $f$ would have to be constant where $f'\ne0$. That a best density exists and is unique for every length is in Lean ([`best_placement`](../lean/GridGeneral/BestMain.lean)). Smoothness of $\varphi$ is not proved.

## What it would simplify

* **The entry.** Sections 1 to 3 become: the formula (1), a table of curves, the lemma, and then only what is special to each curve, that is why $p$ is $\frac12$ or $5$.
* **Lean.** The lemma could be stated once and used for Theorem 4, Theorem 7 and `few_knots`. The proofs have not been inspected for this, so the saving is unknown.
* **The survey.** The oracle part has one picture with three curves.

## What it does not cover

* **Greedy splitting** knows $f$, but its restriction is on the search. It is one point, about $0.29$, and not a curve.
* **Menus much longer than $n^{1/3}$**, where the order is known and the constant is not.
* **(1) is a summary of theorems**, and each has its own conditions and order of limits. For the budget, (1) is exact after minimizing over $r(x)$ with $\int\theta r=\lambda$ (Theorem 3, since $P$ and $E$ determine each other).

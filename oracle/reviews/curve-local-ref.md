# Local referee report on the critical curve

I checked Sections 1, 2 and 6 of [the proof](../notes/critical-curve.md)
and their use in (8). I found no blocking error in these steps. This
review assumes the independent Brownian motions and deterministic cores
in the reduction.

* **Scan.** [Kabluchko, Proposition 1, equation (23)](https://arxiv.org/pdf/1007.0312#page=7)
  applies to the compact parallelogram of endpoints. Its integral is
  $P\int_1^M u^{-2}du=P(1-1/M)$. The opposite-sign overlap costs
  $\exp(-z^2+O_{P,M}(z))$ by Borell, negligible even after multiplying
  by the block count at fixed $P,M$. The powers of $L$ sum to
  $-2/3+3/2-5/6=0$. For clarity, enlarge each omitted gap of starts
  by **$Mq$** on the right for lengths through $Mq$. The scan bound
  then costs $O(M/(P+M))$ in total. Enlarge the entire window only once
  by $L^{-6}$ for longer intervals. Using this larger enlargement on
  each gap would lose the estimate.
* **Minima.** For physical endpoints $a,b$, the joint conditional
  density of minimum $m$ and time $s$ is
  $2H_s(a-m)H_{t-s}(b-m)/\varphi_t(b-a)$. Integrating in $s$ gives
  $2H_t(a+b-2m)/\varphi_t(b-a)$, confirming the sign and factor.
  Mesh refinement gives the stated disintegration. Uniform statements
  can use the radial bridge version throughout the open support.
* **Uniform tails.** For an explicit uniform estimate, proceed as follows.
  Condition on the centred vector bridge fluctuation $D_r$ after time
  $j$ for $0\le r\le1$, independent of $X_j$. With $d=T-j\ge Lb$
  and terminal vector $A$, the path is
  $(1-r/d)X_j+(r/d)A+D_r$. Its norm is at least
  $|X_j|/2-|A|/d-\sup|D|$. Here $|A|/d=O(k\sqrt{l/(Lp)})=o(1)$
  and $\sup|D|$ has bounded exponential moments uniformly by the
  representation $B_r-rB_d/d$. Integrating against the density bound
  on $X_j$ gives the asserted summable estimate. This uses only the
  long side for an edge minimum. The compact lower bound for an empty
  cut must use the full core, as (8) does.
* **Integral law.** At the origin $v'''(0)=2t/u(0)$, hence
  $g(y)=u(0)^{-1}(1+ty^2/3+O(y^3))$, verifying the radial generator
  at zero. Scaling each side gives $4/c^2$ and independence squares
  the reciprocal transform. With $c^2=24/r$ the squared argument
  is $2r e^{-x/2}/(3\sqrt{2\pi})$, as claimed.

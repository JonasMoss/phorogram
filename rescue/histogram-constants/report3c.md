
## Review of the parabolic lower bound

All three agents reviewed [section 3c](../notes/brownian-constant.md) and [the certificate](../sim/constc/chord.py). Referee A assessed the argument independently. Referee B and the third agent also contributed to its derivation. The first two checked the final choice $h=1/3$. No human has read this.

### Referee A

**Accept, computer-assisted.** Conditional atomlessness excludes ties at the countably many exceptional slopes. The strip integral has unit mass by monotone change of variables. Independence is used at deterministic slopes before taking the diagonal limit. The compact-support and moment arguments justify the limiting operations.

I checked the conditional identity $\mathbb E(UV\mid F)=F/3$, threshold argument, Girsanov factors, both Airy transforms, Fourier normalization, spatial recurrences and tail estimate. Numerical checks recovered total probability one and the conditional moment identity at three heights. With $h=1/3$ and $a=9^{1/3}/4$, the certificate gives $K_*\le1.656244223974<53/32$, hence $C^3>27/13568$. Make the use of the Fourier inequality in section 3a explicit.

### Referee B

**Pass.** The positive-variation argument uses only fixed-parameter laws. The conditional identity follows by differentiating the scaling relation. The crossing law accounts for the random slope. I checked the normalization, recurrences and tail estimate.

I separately integrated over both height and frequency by Gauss–Legendre quadrature, evaluating the derivatives of the Airy ratio by Cauchy integrals. This bypasses the polynomial and spatial recurrences. For $h=1/3$ this gave $1.65624422283553$ for the right side of (7). Arb certified $K_*<1.656244224$.

### Third referee

**Pass.** I checked the first-passage exponent, the factor $u+w$ from the change of slope, the Airy Wronskian normalization $2/\rho$ and the Fourier coefficient $(2/\rho)^2/(2\pi)$. The identity $B^{(4)}=2J+t^2B$ with $J>0$ justifies the iterations and the factor $11\cdot32^{11}$ in the tail bound.

I ran the certificate at $a=1/2$. Setting the height cutoff to zero separately recovered total mass $0.9999999999999996$ and $\mathbb E R^3\approx0.887831815326657$, agreeing with a separate contour calculation to 14 decimal places.


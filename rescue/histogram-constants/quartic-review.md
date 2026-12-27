
## Review of the quartic split

Three agents explored constructions. Referee B contributed the quartic barrier, the comparison with a shifted bridge and refinements to the contact bound. Referee A and the third referee independently checked the combined argument in [sections 3b and 3d](../notes/brownian-constant.md) and ran both final certificates with python-flint 0.9.0. No human has read this.

### Referee A

**Accept, computer-assisted.** For the nonconcave barrier, the positive bridge approximation has uniform exponential moments. The endpoint estimate and the immediate crossing argument justify the survival limit. Restricting the perturbation away from the cylinder times leaves only the boundary term after cancellation. Its normalization gives (13).

The FKG argument must take the Gaussian shift at frequency $\sqrt{2}\,t$ first. Conditioning the remaining bridge above zero increases it. Only then can one lower the frequency. The proof follows this order. I checked the degree-two coefficient $4/(3\pi)$, the reflection argument and the covariance estimates. Separate quadrature at seven frequencies confirmed the four moment bounds. I obtained $S_{3/2}>0.0374928706262$ and $C<0.248868296041$.

### Third referee

**Pass, computer-assisted.** I checked the excursion disintegration, the two uses of FKG, the covariance correction on a rectangle and the Gaussian integrals. For the reflection estimate in section 3b, the even part and the absolute odd part have the required lattice property. The sign correlations give the stated monotonicity of the conditional second moment.

The weighted moment in [`excursion.py`](../sim/constc/excursion.py) handles the reflected cells, the diagonal and both Hermite terms correctly. I checked it by independent quadrature at nine frequencies. The two scripts, including [`split.py`](../sim/constc/split.py), gave $b<0.062330$, $q<0.219178$ and $S_{3/2}>0.0374928$. The simpler noise calculation alone would suffice for $C<0.249216$ after splitting.

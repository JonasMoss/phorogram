# Chen, Huang and Studden on spline projection density estimation

**Finding.** The polynomial-spline knot density in our Corollary 2
appears explicitly in Huang and Studden's 1990 technical report, which
attributes it to the 1990 dissertation. Credit the rule there. No
priority claim for the asymptotic constant or learned design should be
made on the basis of this check alone.

## Source trail

1. [Purdue dissertation AAI9104612](https://docs.lib.purdue.edu/dissertations/AAI9104612/).
   Su-Yun Chen, *Nonparametric density estimation by spline projection
   kernels*. The abstract gives the empirical projection estimator,
   integrated risk optimization with respect to knot displacement and
   the order $n^{-2d/(2d+1)}$. Only the abstract was accessible.
2. [Su-Yun Huang's institutional profile](https://staff.stat.sinica.edu.tw/syhuang/)
   lists the 1990 Purdue statistics doctorate, W. J. Studden as adviser,
   the thesis topic and the joint 1993 publication. Reference 2 on
   printed p. 16 of the report below lists the full Purdue thesis title
   under Huang.
3. S.-Y. Huang and W. J. Studden, *Density estimation using spline
   projection kernels*, [Purdue Statistics report 90-52](https://www.stat.purdue.edu/research/technical-reports/1990/),
   September 1990. I inspected the [archived scan](https://web.archive.org/web/20241211125959id_/https://www.stat.purdue.edu/docs/research/tech-reports/1990/tr90-52.pdf#page=11).
   The cover shifts PDF page numbers by one. In the working repository
   the PDF is at `literature/huang-studden-1990-tr90-52.pdf`.
4. [Huang and Studden (1993)](https://doi.org/10.1080/03610929308831214),
   *Communications in Statistics—Theory and Methods* 22, 3263–3285.
   In the journal scan (`literature/huang1993.pdf`), Section 3 treats
   equally spaced knots on the real line. Theorem 3.1 (p. 3274) gives
   the integrated squared bias with the Bernoulli constant. Theorem 3.2
   (pp. 3275–3276) gives integrated variance $1/(nh)+O(1/n)$.
   Section 4 leads directly to the appendix. Cite the report for
   Section 5 and the variable-knot formula.
5. [Huang (1999)](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A9n17.pdf),
   *Statistica Sinica* 9, 137–151. See the introduction, Section 3
   Example 1, Theorem 4.1 and Section 6 for the relationship to the
   earlier work, Bernoulli bias, integrated variance and common bandwidth.

## What the report actually does

| Printed page | Evidence | Relation to the draft |
|---|---|---|
| 2, equations (1.2)–(1.3) | Empirical average of an orthogonal projection kernel, written in a basis with inverse Gram matrix. | Same raw estimation principle for a specified space. |
| 7–8, Property 7 and Section 3 | Bernoulli polynomial bias and pointwise variance for equal spacing on the line. | The order and leading local polynomial bias are precedents. |
| 10, Section 5 | A limiting knot density $p$, local bandwidth $h(x)=h/p(x)$ and two variable-scale kernel proposals. The authors attribute the proportionality below to Huang (1990). | Exact agreement on polynomial-spline shape. A local rescaling of the unit-grid kernel is a different construction from inverting the actual irregular-grid Gram matrix. |
| 11–15, appendix | Proofs of kernel properties and equal-spacing results. | Section 5 has no corresponding variable-grid risk proof in this report. |
| 16, reference 2 | Full thesis title under S. Y. Huang. | Connects the author names and the formula to Purdue's record. |

## Translation of the formula

Put $s=d$ in the report's order notation. On $f>0$ let
$v=(|f^{(s)}|^2/f)^{1/(2s+1)}$. If $0<Z=\int v<\infty$ and the
field is defined almost everywhere, Section 5 gives $p=v/Z$. Our
unscaled intensity is $(2sC_s)^{1/(2s+1)}v$, so the normalized shapes
are identical. In the opening linear-spline example this gives
$p(x)=(3/5)x^{-2/5}$ and quantiles $(j/m)^{5/3}$.

For the polynomial case one can write the draft's functional as
$$
 J_f(Mp)=C_sM^{-2s}\int |f^{(s)}|^2p^{-2s}+M\int fp,
 \qquad \int p=1 .
$$
Its minimizing positive scale, when both integrals are finite and
positive, is
$$
 M_*=\left(2sC_s\frac{\int |f^{(s)}|^2p^{-2s}}{\int fp}\right)^{1/(2s+1)}.
$$
Substitution of $p=v/Z$ gives $M_*=(2sC_s)^{1/(2s+1)}Z$ for positive
$f$ almost everywhere and nonzero energy. Thus normalization by itself
would be a weak distinction once the same risk functional is available.

## Scope of the comparison

The report supplies the attribution for the knot density. The abstract
alone cannot settle priority for the risk on an actual irregular grid,
the use of the same observations for placement and fitting, or the
extension to other operators. State our results directly and leave
those priority questions open.

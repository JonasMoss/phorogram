# Pricing a trend block

Keep the [uncapped Haar charge](knot-price.md) fixed. What is the
statistical cost of adding an affine piece? There are two sources of
optimism, fitting the two coefficients and choosing the partition.

## Exact fixed-partition correction

Write $Y_i$ for the midpoint of the observed fine cell, $Z$ for the raw
fine histogram and $g=EZ$ for the population cell averages. On a fixed
piece $I$ of length $l$ and center $u$, define
$$
 v_I(y)=1_I(y)(l^{-1/2},\sqrt{12/l^3}(y-u)).
$$
These are the two orthonormal affine basis functions, evaluated at cell
centers. Because knots lie on grid boundaries this is also their average
over the observed cell. Let $a_I$ be the sample mean of $v_I(Y_i)$,
$\mu_I=E a_I$ and $D_I$ the sample mean of $\|v_I(Y_i)\|^2$.
For a deterministic partition $M$, $\widehat g_M=P_M Z$ has coefficients
$a_I$. By expanding the square,
$$
 E\|\widehat g_M-g\|^2-\|g\|^2
 =\sum_I E\left[-\|a_I\|^2+
 \underbrace{\frac{2}{n-1}(D_I-\|a_I\|^2)}_{\text{block price}}\right].
$$
Indeed the expectation of the price is twice the trace of the covariance
of $a_I$, by the sample variance identity. With the deterministic model
held fixed the expression inside the sum also equals the usual least
squares leave-one-out score, using the full-sample squared norm and
evaluating each deleted fit at the omitted midpoint. The Haar charge
is an additional geometric regularizer. The identity concerns trend risk
against $g$ before that regularizer. It does not estimate the final
histogram risk against $f$.

Under uniformity a block of $q=Gl$ cells has $ED_I=2-q^{-2}$ and
$\|\mu_I\|^2=l$. The expected total price for $m$ pieces is exactly
$$
 (4m-2-2\sum_I q_I^{-2})/n.
$$
The $-2/n$ accounts for known total mass. Ignoring the midpoint correction
gives the familiar $4/n$ per piece. For varying densities the leading
local version is about $4\bar f_I/n$ for short, well-resolved pieces where
the density is nearly constant. The exact empirical formula is just as
easy to compute using one extra prefix sum of squared midpoints.

**Sharpness.** On the equal reference partition with $k$ pieces,
$\sum D_I\le4k$ pointwise by the basis bound, even for random $k$.
The total empirical price lies in $[0,8k/(n-1)]$. Thus the same
[comparison proof](knot-price.md#why-the-uncapped-version-is-sharp)
preserves the compact budget limits with this price. This paper argument
does not require risk unbiasedness for the selected model.

## What the search costs

For a selected trend $A$, the gap in expectation between test contrast
and training contrast is $2E\langle A,Z-g\rangle$. For a fixed model the
block correction estimates it exactly. After selection the model depends
on the same noise. One exact way to see the missing term is to write
$A_{-i}$ for the trend reselected on deleting observation $i$ and
$F_{-i}$ for the deleted fit with the full-data partition frozen.
Use the same grid and external design constants throughout. Then
$$
 \|A\|^2-\frac2n\sum_i A_{-i}(Y_i)
 =-\|A\|^2+\sum_I\mathrm{price}_I
 +\frac2n\sum_i[F_{-i}(Y_i)-A_{-i}(Y_i)].
$$
The last term is the change in the cross term caused by reselecting.
For exact risk at training size $n-1$ one must also replace the leading
squared norm on the left by the mean deleted squared norm and apply the
same adjustment on the right. This identity explains why an exact search
adjustment need not be a constant per block.

For a simulation diagnostic we know $g$ and record
$O=2n\langle A-g,Z-g\rangle$. Subtracting $g$ reduces noise without
changing the expectation. Compare to $C=n\sum_I\mathrm{price}_I$ on
the same selected partition. The difference in means captures the failure
of the frozen-model correction, including the initial choice of scale.

[Independent diagnostic](../sim/penalized/search.csv), 1,000 draws per
row with the full Haar rule and $6/n$ block price. The last column uses
the uniform convention $c=(EO+2)/E m$ with delta-method Monte Carlo SE.
This matches an average total with a chosen intercept. It is neither a
marginal cost nor an estimate of the optimal tuning constant.

| Law | n | Mean blocks | Mean O | Mean C | Effective c ± SE |
|---|---:|---:|---:|---:|---:|
| Wave | 1000 | 4.00 | 14.16 | 13.35 | 4.04 ± .08 |
| Shifted | 1000 | 4.03 | 13.88 | 13.02 | 3.94 ± .09 |
| Wave | 4096 | 4.18 | 17.12 | 14.33 | 4.57 ± .09 |
| Shifted | 4096 | 5.22 | 24.96 | 20.23 | 5.16 ± .08 |
| Wave | 32768 | 11.62 | 62.99 | 45.28 | 5.59 ± .05 |
| Shifted | 32768 | 11.58 | 64.49 | 44.73 | 5.74 ± .05 |
| Rising | 4096 | 1.22 | 4.35 | 2.33 | 5.22 ± .19 |
| Uniform | 4096 | 1.12 | 3.62 | 2.47 | 5.03 ± .15 |

## Does it matter for the final histogram?

[Paired study](../sim/penalized/price.csv), 100 fresh draws per row,
budget multiplier 1, same wave and phase conventions as the
[geometric study](knot-price.md#paired-comparison). Entries are mean
scaled integrated squared losses. SE is for local minus six.
All three methods use the same full Haar fee.

| Law | n | Six | Four | Local | SE |
|---|---:|---:|---:|---:|---:|
| Wave | 1000 | 4.250 | 4.250 | 4.250 | .000 |
| Shifted | 1000 | 4.703 | 4.703 | 4.703 | .000 |
| Wave | 4096 | 4.142 | 4.140 | 4.141 | <.001 |
| Shifted | 4096 | 4.103 | 4.106 | 4.104 | .002 |
| Wave | 32768 | 4.628 | 4.600 | 4.605 | .015 |
| Shifted | 32768 | 4.567 | 4.553 | 4.549 | .014 |
| Rising | 4096 | .854 | 1.120 | 1.113 | .123 |
| Uniform | 4096 | .075 | .076 | .076 | .001 |

No distance safeguard replaced a fit. The small wave differences and
occasional large rising-density losses give little reason to replace
the default with the fixed-partition correction. In particular, the
local rule's largest scaled loss on the rising density was 10.82.

# Contact integration with lower cutoffs at knots

*Paper error argument for mode 2 of [contact_sum.cpp](../sim/cart/gate/contact_sum.cpp). It extends the [contact integration bounds](cart-contact-sign.md#4-error-of-integration) to [finite witnesses](cart-witness.md#2-finite-witnesses-on-a-continuous-path).*

## Integral and input

Use the same double contact density, without dividing by the free return density. The first and last segments have a continuous linear ceiling with level zero at the respective pin. On every interior segment use either the linear ceiling kernel or the free Gaussian density. At each interior knot integrate from the specified lower cutoff to the smaller adjacent ceiling, treating a free side as $+\infty$. A missing cutoff is $-\infty$. This imposes no lower barrier between knots. An empty or singleton interval gives zero mass.

For a lower mass use a lower ceiling and round each lower cutoff **up**. For an upper mass reverse both choices. This ordering holds already for positive gaps at the pins, hence also in the contact limit. The extra indicators depend only on interior ordinates, so the contact derivation by dominated convergence is unchanged.

Assume $2\le\ell\le5$, between 3 and 300 segments, and for each duration $h$ and pair of ceiling levels $l,r$,
$$
 1/2048\le h\le1/4,\qquad |l|,|r|\le11,\qquad |l-r|\le\sqrt h .
$$
Both outside durations are at least $1/512$. Truncate interior ordinates to $[-11,11]$. With $Q=2^{54}$, [the generator](../sim/cart/gate/certify_contact.py) sends the header `count 2 up` followed for each segment by `p q l r norm band n bottom` and $n$ node and weight pairs. Here $h=p/q$ and the levels are in units of $1/Q$. The reserved pair $l=r=11Q$ denotes a free segment. The lower limit `bottom` at the right knot includes truncation and equals $-11Q$ in the absence of a test. Use $n=0$ for an empty interior range. At the last pin send `n bottom` equal to $1,-11Q$ and one pair $0,Q$. Map the Gauss panels directly to the truncated range, so no panel crosses a lower cutoff or a ceiling.

## Error per mass

**Tails.** An entrance factor at ordinate $y$ has upper bound
$$
 \frac{2(|y|+\sqrt h)}h\phi_h(y)\le\frac6{\sqrt h}\phi_{2h}(y)
$$
since $\sup_z|z|e^{-z^2/4}<1$. Use free densities elsewhere. After doubling the two outside durations, the resulting free return time $t$ lies in $[2,11/2]$ and the return density is below one. Reflection at either level $\pm11$ bounds the loss over all knots by $2\cdot36\cdot512\exp(-242/t)\le 2\cdot36\cdot512/(2.7)^{44}$.

**One coordinate.** As in the [16-point rule argument](cart-contact-sign.md#4-error-of-integration), use panel width at most $\sqrt{h_*}$ and disk radius $R=2\sqrt{h_*}$ for the smaller adjacent duration $h_*$. On the disk around any point of the integration panel, the free exponential has modulus at most $e^2$. For each adjacent segment the reflected exponential has modulus at most
$$
 \exp((R^2+2|l-r|R)/h)\le e^8
$$
by the same reflected exponent inequality. Thus the Gaussian multiplier and both exponentials give a bound $20(e^2+e^8)<65000$ on each ordinary kernel. For an entrance at complex ordinate $z$, the absolute gap is at most $|\Re z|+3\sqrt h$. Using $|\Re z|e^{-(\Re z)^2/(2h)}\le\sqrt h$ gives a bound $8e^2/(h\sqrt{2\pi})<20000$. Cauchy's estimate and the monic Legendre norm therefore give the following common error per coordinate for a single factor or a product of the two incident factors, on an interval of length at most 22,
$$
 \delta=\frac{22\cdot65000^2}{33\binom{32}{16}^2\,2^{32}} .
$$

**Propagation.** Integrated ordinary factors have mass at most one. An entrance integrates to at most $4/\sqrt h<91$ by the first absolute Gaussian moment. Replacing integrations successively by positive quadratures leaves two chains at each error, each of mass at most $(91+\delta)(1+\delta)^{300}<100$. The total analytic allowance per mass is bounded by
$$
 300\cdot100^2\delta+2\cdot36\cdot512/(2.7)^{44}<10^{-10}.
$$
Integer rounding is enclosed separately. Curved ceiling comparisons and height or location subdivision costs require their own bounds.

## Integer ranges

The [directed summation proof](cart-contact-sign.md#5-integer-arithmetic) applies with full band $22Q$ at both contacts. The nodes are increasing and the shortened band on interior steps exceeds $Q\sqrt{80h}$. An omitted integer distance thus has true distance above $\sqrt{80h}$ after allowing for the one unit of uncertainty. Each gap is at most $22Q$, so even four times a gap product is below $2^{119}$. The cutoff comparison occurs before multiplying by $q$. As before, $p\le2048$, $q\le2^{20}$, and the exponential numerator after that check is below $2^{126}$. The contact product before division by $Q$ is at most $22Q^2$, and after division and multiplication by $2q$ it is at most $44Qq$. All fit in 128 bits. The kernel, accumulated mass, dot product, normal multiplier and weighted density have the same runtime bounds as before.

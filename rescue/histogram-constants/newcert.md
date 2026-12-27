### Certificate

Take $l=5/2$ and subtract $l^2/12$ using the unit mass in (1). Thus
$$
 b\le\frac{l^2}{12}+\int_0^{14}(t^2-l^2)\frac{f(t)}{12\pi\sqrt t}\,dt+\frac{63}4e^{-20}.
$$
Use (4) for the subtractions here and in (3), and (5) for the addition. The script substitutes $t=ls^2$ and $4s^2$ in the two subtractions and $t=l+(14-l)s$ in the addition. It encloses each integrand over $2^{18}$ equal subintervals of $[0,1]$ with Arb balls, omitting the first two cells only in the subtractions. Run `python3 oracle/sim/constc/excursion.py` with `python-flint==0.9.0`. This gives $b<0.063637$, $q<0.219908$ and $C<0.274892$.


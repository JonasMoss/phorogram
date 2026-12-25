# One fixed density without flat parts and a gap above $\sqrt n$

*By an AI agent. The theorem is proved in Lean: `exists_density_large_gap` in [Notched.lean](../lean/FreeCuts/Notched.lean). The Lean proof follows this note with small changes: the notches are placed by an enumeration of the rational intervals, the law of large numbers uses Chebyshev's inequality, and the mean in Lemma 4 uses moments in place of a tail bound.*

An elementary relative of Theorem 8 in [free-cuts.md](free-cuts.md). That theorem has a smooth density that is constant on no interval at all, but it is not in Lean and its proof uses Donsker's theorem. Here everything is proved with elementary means, and the price is that the density is zero on some intervals. As in that note $m^-\le m^+$ are the least and the greatest number of occupied bins of minimizers of $\int(H-f)^2$, bins partition $[0,1]$, and a knot is a place $t$ with a count $i$, $\#\{X<t\}\le i\le\#\{X\le t\}$.

> **Theorem.** There is a density $f$ on $[0,1]$ with $0\le f\le3$ that equals a positive constant on no interval, such that for every $C$ there are infinitely many $n$ with
> $$\mathbb E(m^+-m^-)\ge C\sqrt n .$$

For tame densities that are constant on no interval the gap is $o(\sqrt n)$ in $L^2$ (under a weak tail condition). So some regularity is needed there. The density below is zero on some intervals. Such intervals never matter for the gap of tame densities, and they are not called flat parts.

## 1. The density

**Notch.** For an interval $J=[u,u+\epsilon]$ let $f=0$ on the first and on the last quarter (the *dips*), and let $f$ rise linearly from $1$ to $3$ on the middle half (the *ramp*). The mass of $J$ is $\epsilon$, its length.

$f$ is $1$ except on disjoint notches $J_1,J_2,\dots\subset(0,1)$. So
$$
F(x)=x\quad\text{for all }x\text{ outside the interiors of the notches.} \tag{1.1}
$$

*Order of the choices.* After $J_1,\dots,J_k$ the rest of $[0,1]$ is $k+1$ intervals, the *flats of stage $k$*. Then choose $n_k>n_{k-1}$, large as required in section 4. Let $D_k$ be the finite set of all points
$$
\alpha+\tfrac ic(\beta-\alpha),\qquad 0\le i\le c,\ 1\le c\le n_k,\ [\alpha,\beta]\text{ a flat of stage }k .
$$
It contains the ends of the flats. Then put $J_{k+1}$ into the middle third of a longest flat, disjoint from $D_0\cup\dots\cup D_k$, and so short that
$$
|J_j|\le2^{-j}\,\kappa_i\operatorname{dist}(J_j,D_i)^2\qquad(i<j),\qquad\kappa_i=\frac1{4n_i^2}. \tag{1.2}
$$
The total length of all notches is at most $\frac12$. The longest flat of stage $k$ has a length that tends to $0$. So every interval on which $f$ is a positive constant would lie in a flat of every stage, or in a ramp. Both are impossible.

Fix $k$, $n=n_k$, and call the flats of stage $k$ just flats. Later notches lie inside them.

## 2. One bin is optimal on a flat

**Lemma 1.** Let $I=[\alpha,\beta]$ be a flat, with $c\ge1$ observations inside and none at the ends. Among all partitions of $I$ with knots at $\alpha$ and $\beta$ the single bin has the least loss $\int_IH^2-2\int_IHf$.

*Proof.* Let $(t_j,i_j)$ be the knots, counts relative to $\alpha$, $a=\frac c{n|I|}\ge\frac1n$ the height of the single bin, and $e_j=\frac{i_j}n-a(t_j-\alpha)$. Let $y$ be the polygon through $(t_j,e_j)$. It vanishes at $\alpha,\beta$, and $y'=H-a$. With $p=f-1$ and $\int_Iy'=0$ the loss minus that of the single bin is
$$
D=\int_Iy'^2-2\int_Iy'p .
$$
$y'$ is constant on bins, and $p$ has integral $0$ over each notch. So only notches that contain a knot in their interior count: $\int y'p=\int y'\tilde p$, where $\tilde p$ is $p$ on these notches and $0$ elsewhere. Let $M=\max|e_j|$. If $t_j\in J$, then $z=\alpha+\frac{i_j}c|I|\in D_k$, and $|e_j|=a|t_j-z|$. So $\operatorname{dist}(J,D_k)\le M/a$, and by (1.2) the total length of these notches is at most $\kappa_kM^2/a^2$. As $|p|\le2$,
$$
\int\tilde p^2\le\frac{4\kappa_kM^2}{a^2}\le M^2 .
$$
A function that vanishes at both ends of $I$ and takes the value $\pm M$ has $\int y'^2\ge4M^2/|I|\ge4M^2$. So $2|\int y'\tilde p|\le2\|y'\|M\le\|y'\|^2$, and $D\ge0$. $\square$

**Free cuts.** For $0<i<c$ let $z_i=\alpha+\frac ic|I|$. If exactly $i$ of the $c$ observations lie to the left of $z_i$, a cut at $z_i$ does not change $H$. Let $M_I$ be the number of these $i$. ($M_I=0$ if $c=0$.) All these cuts together are free too.

## 3. Knots at the ends of a flat

Let $\alpha\ne0$ be the left end of a flat $I$. To its left is a dip $[\alpha',\alpha)$ of length $v$, and to the left of $\alpha'$ a ramp of length $2v$. No observation lies in a dip. For intervals adjacent to the dip,
$$
L=[l,\alpha'),\ R=[\alpha,r),\qquad P_1,P_2\text{ their probabilities},\quad A_1,A_2\text{ their relative frequencies}.
$$

* **(E1)** $A_1\le\frac32P_1$ and $A_2\le\frac32P_2$ for all $l<\alpha'$ and $r>\alpha$, with observations at $l$ and $r$ counted.
* **(E2)** $(A_1-P_1)^2\le\tau|L|$ and $(A_2-P_2)^2\le\tau|R|$ for all $l,r$, observations at $l$ and $r$ counted or not. Here $\tau=v\theta^2/16$, $\theta=\frac12\min(\frac v8,|I|)$.

**Lemma 2.** Under (E1) and (E2) every partition can be changed, without increasing the loss and without removing knots, so that $\alpha$ is a knot.

*Proof.* Let $[l,r)$ be a bin with $l<\alpha<r$.

*Case 1: $l\ge\alpha'$.* The bin has frequency $A_2$ and probability $P_2$, and its loss is $-A_2(2P_2-A_2)/(r-l)$. By (E1) $A_2\le2P_2$. So cutting off the empty part $[l,\alpha)$ does not increase the loss.

*Case 2: $l<\alpha'$.* Cut at $\alpha'$ and $\alpha$. Let $h=r-l$, $A=A_1+A_2$, $P=P_1+P_2$, $H=A/h$.

*(a) $P\le\theta$.* Then $L$ is inside the ramp, and $r<\beta$. So $P_1\ge|L|$. Also $P_2\ge\frac12|R|$: by (1.1) this is clear if $r$ is in no later notch. If $r\in J$, then $|J|\le\operatorname{dist}(J,\alpha)$ by (1.2), as $\alpha\in D_k$. The old loss is at least $-2AP/h\ge-2AP/v\ge-\frac18A$. By (E1) $2P_i-A_i\ge\frac12P_i$, so the new loss is at most
$$-\tfrac12\Bigl(\frac{A_1P_1}{|L|}+\frac{A_2P_2}{|R|}\Bigr)\le-\tfrac14A .$$
*(b) $P>\theta$.* On the dip the old loss exceeds the new one by $vH^2$. On $L$ and $R$, with $H_i$ the new heights and $\bar f_i$ the means of $f$, it exceeds it by $|\cdot|\,(H-H_i)(H+H_i-2\bar f_i)\ge-|\cdot|\,(H_i-\bar f_i)^2$, and this is at least $-\tau$ by (E2). Also $A\ge P-2\sqrt\tau\ge\frac\theta2$, since $\sqrt\tau\le\frac\theta4$. So $H\ge\frac\theta2$ and $vH^2\ge4\tau$. $\square$

The same holds for a right end $\beta\ne1$. The points $0$ and $1$ are always knots.

**Lemma 3 (the gap).** Let $\mathcal G$ be the set of flats with (E1) and (E2) at their ends inside $(0,1)$. Then $m^+-m^-\ge\sum_{I\in\mathcal G}M_I$.

*Proof.* A minimizer exists. By Lemmas 1 and 2 there is one, $Q$, for which each $I\in\mathcal G$ with an observation is a bin. Cut each of them at all its $M_I$ free places. This is a minimizer with $\sum M_I$ more occupied bins. $\square$

## 4. Probability

**Everything is a uniform sample.** $U=F(X)$ is uniform. By (1.1) $F(\alpha)=\alpha$, and $F(\alpha')=\alpha$ too. So (E1) at $\alpha$ says for all $s>0$: *at most $\frac32ns$ of the $U$ lie in $[\alpha,\alpha+s]$, and at most $\frac32ns$ in $[\alpha-s,\alpha]$*. As $f\le3$, (E2) follows from: *the frequency $A$ of $U$ in $[\alpha,\alpha+s]$ or $[\alpha-s,\alpha]$ satisfies $(A-s)^2\le\frac\tau3s$ for all $s$.* The points $z_i$ are in $D_k$, so in no later notch, and $F(z_i)=z_i$. So $M_I$ is the same function of the $U$. **None of this depends on the later notches.** So $n_k$ can be chosen before them.

**Lemma 4.** There is an absolute $c_0>0$ such that for each $I=[\alpha,\beta]\subset[0,1]$ and $\tau>0$ there is $n_0$ with
$$
\mathbb E\bigl[M_I\,\mathbf 1\{\text{(E1) and (E2) at }\alpha,\beta\}\bigr]\ge c_0\sqrt{n|I|}\qquad(n\ge n_0).
$$

*Proof.* Let $q=|I|$, let $\hat F$ be the empirical distribution function of the $U$, and let $\delta>0$ be small, depending on $I$ and $\tau$. Put $s_0=4\delta$.

* *Law of large numbers.* Let $L_\delta=\{\sup_s|\hat F(s)-s|\le\delta\}$. By Hoeffding's inequality on a grid $\Pr(L_\delta^c)\le C_\delta e^{-\delta^2n/2}$. As $M_I\le n$, $\mathbb E[M_I\mathbf 1_{L_\delta^c}]\to0$.
* *Only small $s$ matter.* Let $L_\delta$ hold, and let the numbers in $[\alpha,\alpha+s]$ be at most $\frac32ns$ for $s\le s_0$. For $s\ge s_0$ they are at most $n(s+2\delta)\le\frac32ns$. So (E1) holds. For $s\le s_0$ $(A-s)^2\le s^2\le s_0s$, for $s\ge s_0$ $(A-s)^2\le4\delta^2\le\delta s$. So $(A-s)^2\le4\delta s$ always, and this is (E2) for small $\delta$.
* *Daniels' theorem.* Let $m$ observations be independent and uniform on $[0,x]$, and $\lambda>1$. The probability that for all $s$ at most $\lambda m\frac sx$ of them are in $[0,s]$ is $1-\frac1\lambda$. (With $a=\frac x{\lambda m}$, the volume of $\{u\in[0,x]^m:\#\{u\le s\}\le\frac sa\ \forall s\}$ is $V_m(x)=x^{m-1}(x-ma)$ for $x\ge ma$. Split by the largest coordinate: $V_m(x)=m\int_{ma}^xV_{m-1}$.)
* *Four independent parts.* Let $\frac c3\le i\le\frac{2c}3$, where $c$ is the number of observations in $I$. Fix which observations lie in $[0,\alpha)$, in $(\alpha,z_i)$, in $(z_i,\beta)$ and in $(\beta,1]$, with $i$ in the second and $c-i$ in the third. Given this, the parts are independent uniform samples. Apply Daniels' theorem with $\lambda=\frac54$ to the first and third part at their right ends and to the second and fourth at their left ends. All four conditions hold with probability at least $5^{-4}$. The density of observations in the second and third part is $\frac cq$, and on $L_\delta$ all four densities are at most $n(1+C\delta)$. So on $L_\delta$ the four conditions give (E1) for $s\le s_0$. Summing over all choices and all $i$,
$$
\mathbb E[M_I\mathbf 1\{\text{(E1), (E2)}\}]\ge5^{-4}\,\mathbb E M'_I-\mathbb E[M_I\mathbf 1_{L_\delta^c}],
$$
where $M'_I$ counts only the $i$ in the middle third.
* *The mean.* Given $c$, $\mathbb EM'_I=\sum_{c/3\le i\le2c/3}\binom ci(\frac ic)^i(1-\frac ic)^{c-i}\ge c_1\sqrt c$ by Stirling's formula, and $c\ge\frac{nq}2$ with probability at least $\frac12$ for large $n$. $\square$

**End of the proof.** By Lemmas 3 and 4 and linearity, for $n_k$ large enough,
$$
\mathbb E(m^+-m^-)\ge c_0\sqrt{n_k}\sum_I\sqrt{|I|}\ge c_0\sqrt{n_k}\,\frac{\sum_I|I|}{\max_I\sqrt{|I|}}\ge\frac{c_0}{2\max_I\sqrt{|I|}}\sqrt{n_k}\qquad(n=n_k).
$$
The sum is over the flats of stage $k$, and $\max|I|\to0$ as $k\to\infty$. $\blacksquare$

## 5. Remarks

* *Why $C$ can be large.* Cutting a flat of length $q$ into $N$ pieces raises $\sum\sqrt{|I|}$ from $\sqrt q$ to $\sqrt{Nq}$. The gap adds up over the pieces.
* *Only a sequence of $n$.* Between $n_k$ and $n_{k+1}$ the next notches become visible, and nothing is claimed.
* *Exact balance is needed.* If the notches did not keep their mass, $F$ would be curved on the set where $f=1$, and the cuts would no longer be free.

# The excess of a mesh over the free optimum

**Status.** Draft.

* *Proved on paper, first pass, not yet re-read by a second pair of eyes:* $c_1r^{-1/2}\le\varphi(r)-C\le c_2r^{-1/2}$ for all real $r\ge1$ (Theorem 1). There is no logarithm. The constants are not computed.
* *Written as a sketch:* the crude bounds on rare events in 3.2 and the choice of small constants in 4.2 are given in short form.
* *Open:* the limit of $r^{1/2}(\varphi(r)-C)$.
* *What failed:* rounding every knot and bounding the path near the knots by its maximum gives only $r^{-1/2}\sqrt{\log r}$. Interpolating the noise (Stein's identity) gives a bound in the wrong direction. See section 6.
* *Not done:* no numerical check of the lemmas was run for this note. The simulated differences quoted in section 5 are from an earlier run.
* *Next step:* re-read section 3.4, run the check in section 5, then write out 3.2 and 4.2 in full.

## 1. Statement

$W$ is a Brownian motion. A partition $P$ of $[0,\ell]$ has knots $0=k_0<\dots<k_m=\ell$, bins of length $L_i=k_i-k_{i-1}$, increments $D_i=W(k_i)-W(k_{i-1})$ and slopes $s_i=D_i/L_i$. For $\varepsilon\ge0$
$$F_\varepsilon(P,W)=\sum_i\Bigl(\frac{L_i^3}{12}+\frac{D_i^2+\varepsilon}{L_i}\Bigr).$$
$V_r(\ell)$ is the minimum of $F_0$ over partitions with knots in $\frac1r\mathbb Z$, $\varphi(r)=\lim_\ell\mathbb E V_r(\ell)/\ell$ and $C=\lim_{r\to\infty}\varphi(r)=\inf_r\varphi(r)$. These limits exist, and $\varphi(qr)\le\varphi(r)$ for integers $q\ge1$ ([grid-general.md](grid-general.md), Lemma A1).

**Theorem 1.** There are constants $0<c_1\le c_2<\infty$ with
$$c_1r^{-1/2}\le\varphi(r)-C\le c_2r^{-1/2}\qquad(r\ge1).$$
Moreover $\varphi(r)-\varphi(2r)\ge c_1r^{-1/2}$ for $r\ge r_0$.

$K$ is a constant that may change from line to line. It does not depend on $r$, $q$ or $\ell$. Write $\kappa_i=s_{i+1}-s_i$ for the kink at an interior knot and $\lambda_i=L_i+L_{i+1}$. Then $\sum_i\lambda_i\le2\ell$.

## 2. Deterministic lemmas

**Lemma 1 (optimal knots).** Let $P$ minimize $F_\varepsilon$ over partitions with knots in a given finite set. At each interior knot, with $a=L_i$, $b=L_{i+1}$,
$$|\kappa_i|\le\tfrac12\lambda_i,\qquad ab\ge\sqrt{2\varepsilon},\qquad \frac1a+\frac1b\le\frac{\lambda_i}{\sqrt{2\varepsilon}}.$$

*Proof.* Remove the knot. The cost changes by $\frac{ab(a+b)}4-\kappa_i^2\frac{ab}{a+b}-\varepsilon(\frac1a+\frac1b-\frac1{a+b})\ge0$. This gives the first claim. If $a\le b$ the last bracket is at least $\frac1a$, and $\frac{ab(a+b)}4\le\frac{ab^2}2$. So $2\varepsilon\le a^2b^2$. The third claim is $\frac{a+b}{ab}\le\frac{a+b}{\sqrt{2\varepsilon}}$. $\square$

**Lemma 2 (the price of the penalty).** If $\ell\ge\varepsilon^{1/4}$, then $\min F_0\le\min F_\varepsilon\le\min F_0+K\sqrt\varepsilon\,\ell$ over partitions with knots in the same set.

*Proof.* Take an optimal partition for $F_0$ and merge bins. Merging does not raise $\sum D_i^2/L_i$, by Cauchy and Schwarz. Let $s=\varepsilon^{1/4}$. Call a bin big if $L\ge s$. Consider a maximal run of small bins, of total length $a$.

* If $a\ge s$, cut the run into groups of length $w\in[s,3s)$. A group costs at most $w^3/12+\varepsilon/w\le2s^2w$.
* If $a<s$, the run touches a big bin, since $\ell\ge s$. Give it to the big bin on its left, or on its right if there is none on the left. A big bin $L$ gets at most two runs. If $aL\ge s^2$, make the run one bin. It costs at most $a^3/12+\varepsilon/a\le s^2(a+L)$. If $aL<s^2$, merge the run into the big bin. The new length $\hat L$ is at most $3L$, and $(\hat L^3-L^3)/12\le\hat L^2(\hat L-L)/4\le\frac92s^2L$.

For a big bin $\varepsilon/\hat L\le s^3\le s^2L$. Add up: the increase is at most $Ks^2\ell$. $\square$

**Lemma 3 (blocks).** Let the mesh $\frac1N\mathbb Z$ contain $u\mathbb Z$ with $1\le u<2$, and let $\ell\in u\mathbb N$. Then $\mathbb E V_N(\ell)\le\ell\varphi(N)+K$.

*Proof.* It is enough that $\mathbb E V_N(\ell_1)+\mathbb E V_N(\ell_2)\le\mathbb E V_N(\ell_1+\ell_2)+K$, since then $\mathbb E V_N-K$ is superadditive. Let $z=\ell_1$, let $p$ be the last knot $\le z-u$ of an optimal partition of $[0,\ell_1+\ell_2]$, and $t=z-u-p$. On the left block keep the knots up to $p$. If $t<u/2$, add the bin $[p,z]$. If $u/2\le t<8u$, add $[p,z-u]$ and $[z-u,z]$. If $t\ge8u$, also cut $[p,z-u]$ at a lattice point nearest to its middle. The two pieces are at most $\frac58t$, so their cubes add to less than $0.4t^3$. That leaves a slack of $t^3/20$. Do the same on the right block. The old bin that covers $[z-u,z+u]$, or the old bins there, have cubes at least $t^3$ plus the same on the right. The new squares are at most a constant times $\sup_{v\le9u}$ and $\sup_{v\ge8u}(\mathrm{osc}^2(v)/v-c\,v^3)$ terms, where bins are at least $u/2$ long and $\mathrm{osc}(v)$ is the oscillation of $W$ within distance $v$ of $z$. These have a finite mean. $\square$

## 3. Upper bound

### 3.1 Set-up

Fix $r\ge r_0$ and an integer $q\ge2$. For $r<r_0$ use $\varphi(r)\le\frac1{12r^2}+r$. Let $u=\lceil r\rceil/r$, $\ell=u\lceil\sqrt r\rceil$, so $\sqrt r\le\ell\le4\sqrt r$, and $\varepsilon=\frac1{2r}$, so $\sqrt{2\varepsilon}=r^{-1/2}$. The coarse mesh is $\frac1r\mathbb Z$, the fine mesh is $\frac1{qr}\mathbb Z$. A *cell* is an interval of length $\frac1r$ of the coarse mesh.

For a set $S$ of cells, a knot is *allowed* if it is in the coarse mesh, or a fine point inside a cell of $S$. Let $V(W;S)$ be the minimum of $F_\varepsilon$ over partitions of $[0,\ell]$ with allowed knots. Let every cell be in $S_\theta$ with probability $\theta$, independently, and independently of $W$. Put $f(\theta)=\mathbb E V(W;S_\theta)$. Then $f(0)$ belongs to the coarse mesh and $f(1)$ to the fine mesh, and
$$-f'(\theta)=\sum_c\mathbb E\,G_c,\qquad G_c=V(W;S_\theta\setminus c)-V(W;S_\theta\cup c)\ge0 .$$

**Proposition 2.** $f(0)-f(1)\le K\ell r^{-1/2}$.

*Theorem 1, upper half, from Proposition 2.* By Lemmas 2 and 3
$$\ell\varphi(r)\le f(0)\le f(1)+K\ell r^{-1/2}\le\mathbb E V_{qr}(\ell)+K\ell r^{-1/2}\le\ell\varphi(qr)+K+K\ell r^{-1/2}.$$
Divide by $\ell\ge\sqrt r$ and let $q\to\infty$. The first step uses that $\varphi(r)\le\mathbb EV_r(\ell)/\ell$ for each $\ell$, by subadditivity.

### 3.2 A good event

Let $\mathcal G$ be the event that

1. $|W(t)-W(s)|\le r^{1/32}|t-s|^{1/2}$ for $|t-s|\ge\frac1r$, and the oscillation on each cell is at most $r^{1/32}r^{-1/2}$;
2. for every $S$, every bin of an optimal partition is at most $r^{1/8}$ long;
3. the levels in 3.4 satisfy $\mathrm{lev}_m(c)<n_m$ for $m=M,M+1$ and all $c$.

Its complement has probability at most $r^{-20}$, if the constant in the choice of $M$ is large. Point 1 is a union bound. For 2, cut a bin of length $L\ge8$ at the points of $u\mathbb Z$ inside it, with end pieces of length in $[u,2u)$. By optimality $L^3/12\le KL+2\sum_jO_j^2$, where $O_j$ is the oscillation on $[ju,(j+1)u]$ and at most $2L$ of them occur. $O_j^2$ has an exponential moment, so this has probability at most $e^{KL-cL^3}$. Point 3 is a union bound.

On $\mathcal G^c$ use $0\le G_c\le\ell^3/12+(W_\ell^2+\varepsilon)/\ell$, the cost of a single bin, and the inequality of Cauchy and Schwarz. This contributes at most $r^{-5}$ to $\sum_c\mathbb EG_c$.

On $\mathcal G$ an optimal partition has
$$L_i\ge r^{-1/2-1/8}=r^{-5/8},\qquad|s_i|\le r^{1/32}L_i^{-1/2}\le r^{11/32}.\tag{3.1}$$

### 3.3 Moving knots

**Lemma 4.** Let $P$ be optimal for $(W;S)$ on $\mathcal G$. Move the knots $k_i$, $i\in I$, by at most $\rho/r$ with $\rho\le r^{1/32}$, and change the path so that the value at the moved knot differs from $W(k_i)$ by $x_i$, with $|x_i|\le yr^{-1/2}$. The values at the other knots stay. Then the cost grows by at most
$$K\sum_{i\in I}\lambda_i\bigl((y+y^2)r^{-1/2}+r^{-5/8}\bigr).$$

*Proof.* Let $u_i$ be the shifts, $v_i=u_i-u_{i-1}$, $L_i'=L_i+v_i$ and $z_i=x_i-x_{i-1}-s_iv_i$. By (3.1) $|v_i|\le L_i/2$. Then
$$\frac{D_i'^2}{L_i'}-\frac{D_i^2}{L_i}=2s_i(x_i-x_{i-1})-s_i^2v_i+\frac{z_i^2}{L_i'} .$$
Summation by parts gives
$$\sum_i\Bigl(\frac{D_i'^2}{L_i'}-\frac{D_i^2}{L_i}\Bigr)=-2\sum_i\kappa_ix_i+\sum_i\kappa_i(s_i+s_{i+1})u_i+\sum_i\frac{z_i^2}{L_i'} .$$
Use Lemma 1 for each term.

* First term: at most $\lambda_iyr^{-1/2}$ per moved knot.
* Second: at most $\lambda_ir^{11/32}\rho/r\le\lambda_ir^{-5/8}$.
* Third: at most $K(x_i^2+s^2u_i^2)(\frac1{L_i}+\frac1{L_{i+1}})\le K(y^2r^{-1}+r^{-5/4})\lambda_ir^{1/2}$.
* Cubes: at most $|u_i|(L_i^2+L_{i+1}^2)\le K\frac\rho r r^{1/8}\lambda_i\le K\lambda_ir^{-27/32}$.
* Penalty: at most $K\varepsilon\lambda_ir^{1/2}\cdot\frac\rho rr^{5/8}\le K\lambda_ir^{-1/2-11/32}$. $\square$

If $x_i=0$ only $r^{-5/8}$ remains. This is the point of the next step: match the value at the knot exactly, by a random shift of the path, and never pay for a large value.

### 3.4 Proof of Proposition 2

*Scales.* Let $n_m=2^{m+1}$ and let $C_0(c)=c$. Let $C_m(c)$ be the cell $c$ with the same number of cells added on both sides, $\rho_m$ cells in all, $w_m=\rho_m/r$, with $\rho_0=1$ and $\rho_{m+1}/\rho_m$ between $5n_m^4$ and $Kn_m^4$. Let
$$\mathrm{lev}_m(c)=w_m^{-1/2}\sup_{t\in C_m}|W(t)-W(\text{left end of }C_m)| .$$
Let $M$ be the first index with $n_M\ge\sqrt{K_1\log r}$. Then $\rho_{M+1}\le\exp(K(\log\log r)^2)\le r^{1/32}$. For a cell let $m$ be the largest index with $\mathrm{lev}_m(c)\ge n_m$, and $m=-1$ if there is none. On $\mathcal G$ we have $m\le M-1$. Put
$$D=C_{m+1}(c),\quad E=C_{m+2}(c),\quad n=n_{m+1}.$$
By the choice of $m$ the levels of $D$ and $E$ are below $n$ and $2n$.

*One cell.* Work on $\mathcal G$ and let $G_c>0$. The optimal partition $P^+$ for $S\cup c$ has a knot $k$ inside $c$. By (3.1) it has no other knot in $E$, and $E\subset[0,\ell]$. Let $X$ be the path $W$ with its bridge on $D$ replaced by an independent bridge, conditioned to have supremum at most $2\sqrt{w_{m+1}}$. That condition has probability at least $\frac12$. Let $\psi$ be $1$ on $D$, $0$ outside $E$ and linear in between. Let $e$ be the left end of $c$ and
$$h^*=W(k)-X(e),\qquad|h^*|\le H:=3n\sqrt{w_{m+1}} .$$
The path $X+h^*\psi$ has the value $W(k)$ at $e$, and equals $W$ at all other knots of $P^+$. The point $e$ is in the coarse mesh. So $P^+$ with $k$ moved to $e$ is allowed for $S$, and Lemma 4 with $x=0$ gives
$$V(X+h^*\psi;S)\le V(W;S\cup c)+K\lambda_cr^{-5/8},$$
where $\lambda_c$ is the $\lambda$ of $k$. Let $G^0$ be the least cost with allowed knots of $S$, none inside $D$. It is the same for $W$ and $X$, and $V(W;S\setminus c)\le G^0$. Hence
$$G_c\le\bigl[G^0-V(X;S)\bigr]+\bigl[V(X;S)-V(X+h^*\psi;S)\bigr]+K\lambda_cr^{-5/8}.$$

*Second bracket.* $h\mapsto V(X+h\psi;S)$ is a minimum of finitely many smooth functions. At almost every $h$ its derivative is $-2\sum_i\kappa_i\psi(k_i)$ at the optimal partition for $X+h\psi$. So the bracket is at most
$$\int_{-H}^H2\sum_{k_i\in E}|\kappa_i(X+h\psi;S)|\,dh .$$
This does not depend on $k$ or on the old bridge of $W$ on $D$.

*First bracket.* If the good event holds for $X$, the optimal partition for $(X;S)$ has at most one knot inside $D$. Move it to the left end of $D$. Here $y\le Kn\rho_{m+1}^{1/2}$. So the bracket is at most $Kn^2\rho_{m+1}r^{-1/2}\sum_{k_i\in D}\lambda_i(X;S)$. The bad event for $X$ is treated as in 3.2.

*Expectations.* Condition on $W$ outside $D$, on $S$ and on the new bridge. The bounds for both brackets are then fixed. The old bridge on $D$ is independent of all this.

1. The level of $D$ is below $n$, so the chord of $W$ over $D$ changes by at most $n\sqrt{w_{m+1}}\,\rho_m/\rho_{m+1}\le\frac14n_m\sqrt{w_m}$ over $C_m$. So $\mathrm{lev}_m\ge n_m$ forces the old bridge to change by $\frac34n_m\sqrt{w_m}$ within $C_m$. This has conditional probability at most $p_m=Ke^{-n_m^2/32}$. For $m=-1$ put $p_{-1}=1$.
2. For $\Phi\ge0$ we have $\mathbb E\Phi(X,S)\le2\,\mathbb E\Phi(W,S)$.
3. The law of $X+h\psi$ has the density $e^{N-\sigma^2/2}$ with respect to that of $X$, where $N=h\int\psi'\,dX$, since $\psi$ is constant on $D$. The legs of $\psi$ are longer than $w_{m+2}/4$. The oscillation on $E$ is at most $Kn\sqrt{w_{m+2}}$, and $|h|\le3n\sqrt{w_{m+1}}$. So $|N|\le Kn^2(\rho_{m+1}/\rho_{m+2})^{1/2}\le K$. The density is bounded where it is used.

*Sum over the cells.* A given knot lies in at most $2\rho_{m+2}$ of the intervals $E(c)$. All terms on the right belong to the same set $S$. By Lemma 1 $\sum_i|\kappa_i|\le\ell$, and $\sum_i\lambda_i\le2\ell$, for every path. So
$$\sum_c\mathbb E\,G_c1_{\mathcal G}\le K\ell r^{-1/2}\sum_{m\ge-1}p_m\,n_{m+1}^2\rho_{m+2}^2+Kr^{-5/8}\,\mathbb E\sum_c\lambda_c(S_\theta\cup c).$$
Since $\rho_{m+2}\le(Kn_{m+1}^4)^{m+2}$ and $p_m=Ke^{-4^{m+1}/32}$, the series converges. In the last term $\lambda_c$ is zero if $c$ has no knot inside. The event $c\in S_\theta$ has probability $\theta$ and is independent of the rest, so
$$\mathbb E\sum_c\lambda_c(S_\theta\cup c)=\frac1\theta\,\mathbb E\sum_c\lambda_c(S_\theta)1_{c\in S_\theta}\le\frac{2\ell}\theta .$$
Therefore $-f'(\theta)\le K\ell r^{-1/2}+K\ell r^{-5/8}/\theta+r^{-5}$. Integrate over $\theta\in[r^{-4},1]$. The second term gives $K\ell r^{-5/8}\log r$. For $\theta<r^{-4}$ use $-f'\le Kr^3$. $\square$

## 4. Lower bound

### 4.1 A local event

Let $\theta=\frac15$, $T=20$, $c_0=\frac1{40}$, $B=600$. The numbers $\varrho$ and $\eta\le\varrho$ are small constants, chosen after these, with $B\varrho\le5$. Let $\sigma=\frac1r$, small compared with $\eta$. For $e\in\sigma\mathbb Z$ write $\widetilde W(t)=W(e+t)-W(e)$. The event $A_e$ says, on both sides of $e$ and for mesh points $t$,

* $\widetilde W(\pm\sigma)\in[1,2]\,\sigma^{1/2}$;
* $\widetilde W(t)\ge B|t|$ for $0<|t|\le\varrho$;
* $5\le\widetilde W\le7$ for $\varrho\le|t|\le1-\varrho$, and $\widetilde W\le7$ for $|t|\le1$;
* $|\widetilde W+\theta|\le\eta$ for $1\le|t|\le T$, and $|\widetilde W+\theta|\le\eta+|t|-T$ for $|t|\ge T$;
* steps of the mesh change $\widetilde W$ by at most $\eta$ on $1-\varrho\le|t|\le1$.

So the path has an excursion on each side of $e$, touches down at $e$ at height $0$, and is flat at height $-\theta$ outside.

**Lemma 5.** $\mathbb P(A_e)\ge c\,\sigma$ for $r\ge r_0$, with $c>0$ fixed.

*Proof.* The two sides are independent. On one side the first step has a fixed probability. Then $Y(s)=\widetilde W(\sigma+s)-B(\sigma+s)$ starts at $y_0\ge\frac12\sigma^{1/2}$. Take a small fixed $t_1$. The density at time $1$ of a Brownian motion from $x$, killed outside $(0,3)$, is
$$\tfrac23\sum_j\sin\tfrac{\pi jx}3\sin\tfrac{\pi jy}3e^{-j^2\pi^2/18}\ge0.19\,\sin\tfrac{\pi x}3\qquad(1\le y\le2).$$
Here $|\sin j\alpha|\le j|\sin\alpha|$ was used for $j\ge2$. After scaling, and a drift that costs a fixed factor, $Y$ stays positive on $[0,t_1]$ and ends in $[1,2]\sqrt{t_1}$ with probability at least $c\,y_0/\sqrt{t_1}\ge c\,\sigma^{1/2}$. From there on the path stays in an open tube, and then in a cone, with a probability bounded below. The last point of the event fails with probability tending to $0$. Multiply the two sides. $\square$

Two points $e<e'$ with $A_e$ and $A_{e'}$ are more than $T-\frac12$ apart. If $e'-e<\frac12$, each of $W(e),W(e')$ is larger than the other. If $\frac12\le e'-e\le T-\frac12$, look at $e'+\frac12$ and $e-\frac12$. This gives $W(e)-\theta+\eta\ge W(e')+5$ and the same with $e$ and $e'$ exchanged, which is impossible.

### 4.2 The optimal partition near $e$

**Lemma 6.** Let $A_e$ hold with $[e-T,e+T]\subset[0,\ell]$. Every optimal partition for $F_0$ on the mesh $\sigma\mathbb Z$ has a knot at $e$. Its neighbours are at distances $\alpha,\beta\in[\frac12,7]$, at heights $a,b$ with $-a\ge c_0\alpha$ and $-b\ge c_0\beta$.

*Proof.* Put $e=0$. A new knot in a bin $w=\alpha+\beta$, at distance $D$ from the chord, lowers the cost if $|D|<\alpha\beta/2$.

*(a) There are knots in $[-T,-1]$ and in $[1,T]$.* Otherwise a bin covers $[-T,-1]$, say. Insert a knot near the middle. Then $\alpha,\beta\ge9$ and $|D|\le2\alpha\beta/w+8<\alpha\beta/2$. Let $A^*$ be the last knot $\le-1$ and $B^*$ the first knot $\ge1$. Put $x=-1-A^*$ and $x'=B^*-1$.

*(b) Bounds.* Between $A^*$ and $B^*$ compare with the knot $0$, and a knot near $-2$ if $x>2$, and one near $2$ if $x'>2$. The optimal cost there is at least $(x^3+x'^3)/12$ plus its squares. It follows that $x,x'\le5$ and that the squares are at most $5$. So no knot in between is higher than $4$, up to $\eta$. All knots in between are then in $Z_-=(-1,-1+\varrho)$, $Z_0=(-\varrho,\varrho)$ or $Z_+=(1-\varrho,1)$.

*(c) A comparison.* Let $m(x)=\frac{x^3+1}{12}+\frac{\theta^2}{1+x}$. There is a partition with knots $A^*$, $B^*$, $0$ and at most one knot in $Z_-$ and one in $Z_+$, of cost at most $m(x)+m(x')+K\sqrt\varrho$. For $x\ge\sqrt\varrho$ take a mesh point of $Z_-$ where the path is within $\eta$ of $-\theta/(1+x)$. It exists because the path passes from above $5$ to $-\theta$ in small steps. For $x<\sqrt\varrho$ take none.

*(d) There is a knot in $Z_0$.* Otherwise the cubes are at least $\frac{x^3+x'^3+8}{12}-K\varrho$. This is more than (c), since $\frac8{12}>\frac2{12}+2\theta^2$.

*(e) Slopes.* Drop all knots of $Z_-$ but the last. This costs at most $K\varrho$. Let the first knot in $Z_0$ have height $\zeta\ge0$. The left part costs at least, up to $K\varrho$,
$$\frac{x^3+1}{12}+\frac{(a+\theta)^2}{x+\varrho}+(\zeta-a)^2\quad\text{or}\quad\frac{(1+x)^3}{12}+\frac{(\zeta+\theta)^2}{1+x},$$
with or without a knot of height $a$ in $Z_-$. Both are at least $m(x)-K\varrho$. The same holds on the right. By (c) each side is within $K\sqrt\varrho$ of $m$. Hence $\zeta\le K\sqrt\varrho$ and $a\le-\frac\theta{1+x}+K\varrho^{1/4}\le-\frac\theta7$. Then $-a/\alpha\ge\theta/8=c_0$. If there is no knot in $Z_-$, then $a\le-\theta+\eta$ and $\alpha\le6+\varrho$, which gives the same.

*(f) One knot in $Z_0$, and it is $0$.* Let $d$ be the largest distance from $0$ of a knot in $Z_0$, and suppose $d>0$. Replace all knots in $Z_0$ by $0$. The cubes grow by at most $25d$. The knot at distance $d$ has height at least $Bd$. So the squares fall by at least
$$2Bd\Bigl(\frac{|a|}{\alpha+d}+\frac{|b|}{\beta+d}\Bigr)-d\Bigl(\frac{a^2}{\alpha^2}+\frac{b^2}{\beta^2}\Bigr)\ge2d(Bc_0-1)=28d .$$
The cost falls, a contradiction. $\square$

### 4.3 The gain from the midpoints

Let $P$ be optimal on the mesh $\frac1r\mathbb Z$, and compare with the mesh $\frac1{2r}\mathbb Z$. For each $e$ with $A_e$ let $e_+=e+\frac1{2r}$. Given the path on the coarse mesh,
$$W(e_+)-W(e)=\tfrac12\bigl(W(e+\tfrac1r)-W(e)\bigr)+\tfrac g{2\sqrt r},\qquad g\sim N(0,1),$$
with independent $g$. If $g\in[-5,-4]$, the left side is $\xi/\sqrt r$ with $\xi\in[-2,-1]$. Move the knot $e$ to $e_+$ in that case. By Lemma 6 the cost changes by at most
$$\frac{2\xi}{\sqrt r}\Bigl(\frac{|a|}\alpha+\frac{|b|}\beta\Bigr)+\frac Kr\le-\frac{4c_0}{\sqrt r}+\frac Kr .$$
Different $e$ use disjoint bins, so the gains add up. There are at least $r(\ell-2T)$ points $e$. By Lemma 5
$$\mathbb E V_r(\ell)-\mathbb E V_{2r}(\ell)\ge r(\ell-2T)\cdot\frac cr\cdot\mathbb P(-5\le g\le-4)\cdot\frac{2c_0}{\sqrt r}\qquad(r\ge r_0).$$
Divide by $\ell$ and let $\ell\to\infty$. This is $\varphi(r)-\varphi(2r)\ge c_1r^{-1/2}$, and $\varphi(2r)\ge C$. For $1\le r<r_0$ let $q=\lceil r_0\rceil$. Then $\varphi(r)-C\ge\varphi(qr)-C\ge c_1(qr)^{-1/2}$. $\square$

## 5. Numbers

An earlier simulation on nested meshes gave $\varphi(r)-\varphi(2r)=0.0775,0.0468,0.0300,\dots,0.0018,0.0012$ for $r=2,4,8,\dots,1024,2048$. The local exponent goes from $0.73$ to about $0.55$. The value $\sqrt r(\varphi(r)-\varphi(2r))/(1-2^{-1/2})$ is $0.19$ at the end and still falls. This agrees with Theorem 1. It does not show a limit.

A check that is still to be run: for the optimal partition with $\varepsilon=\frac1{2r}$ on a fine mesh, the mean of $\sum_i\lambda_i\,(1+\mathrm{osc}_i^2)$ per unit length, with $\mathrm{osc}_i$ the oscillation of $\sqrt rW$ on the cell of $k_i$, should stay bounded as $r$ grows. A growth like $\log r$ would speak against section 3.4.

## 6. Remarks

*Why the exponent is $\frac12$.* The kinks satisfy $\sum_i|\kappa_i|\le\ell$ however many knots there are. This removes the problem of the many small knots. The second-order terms need $\sum_i1/L_i\le K\ell r^{1/2}$, which the penalty $\varepsilon=\frac1{2r}$ gives at a price of $r^{-1/2}$.

*Why a maximum is not enough.* Rounding costs $|\kappa_i|$ times the oscillation of the path on the cell of $k_i$. The optimal knots choose their cells, so they could prefer cells with a large oscillation. The maximum over all cells gives $\sqrt{\log r}$. Section 3.4 shows that the choice does not matter, by comparing a cell with a rare path to typical paths that are shifted by a tent.

*The limit.* Open. Theorem 1 gives $0<\liminf r^{1/2}(\varphi(r)-C)\le\limsup r^{1/2}(\varphi(r)-C)<\infty$. A proof would need the joint limit of the kinks of order one and the path near them, and that small bins do not contribute.

## 7. Parts suited to Lean

* Lemmas 1 and 2 are finite and deterministic. They are the best place to start.
* The summation by parts in Lemma 4 is algebra. The rest of Lemma 4 is bookkeeping.
* Lemma 3 is close to the block lemmas that exist for `gridC`.
* Section 4.3 is short once Lemmas 5 and 6 are given. Lemma 6 is elementary but has many cases. Lemma 5 needs a lower bound for a random walk that stays positive.
* Section 3.4 is the hardest. It needs the derivative of $f$, the resampled bridge and a shift of the path. On the fine mesh all of this is about finitely many Gaussian variables.

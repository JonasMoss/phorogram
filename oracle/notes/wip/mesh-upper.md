# Upper bound for the mesh excess: the route for Lean

**Status.** Proved in Lean: `mesh_excess_upper` in `oracle/lean/MeshExcess/UpperMain.lean`. A second agent read all steps on paper and recomputed the constants, and found them correct. No human has read it. It replaces section 4 and Lemmas 4, 5, 7 and 8 of [mesh-excess.md](../mesh-excess.md) by a shorter argument.

**Theorem.** There is $K$ with $\varphi(r)-C\le K r^{-1/2}$ for all real $r\ge1$.

**What is new.** The mesh is halved once, and the sum over the dyadic scales is geometric. A small *tax* is put on every knot next to a large increment. The tax costs only $O(r^{-1/2})$. If a taxed knot is used, then a path with a fresh bridge near this knot has no tax there, and its optimum is lower by a definite amount. So the fresh path must also have a knot nearby. The fresh path is independent of the large increment, so taxed knots are rare. The following parts of section 4 are not needed: the random set of cells, the parameter $\theta$, the tent, Cameron and Martin, the global good event, the length $\ell\approx\sqrt r$, the block lemma.

$K$ is a constant that may change from line to line. It does not depend on $\delta$, $M$ or $m$.

## 1. Units

Fix a fine mesh of width $\delta\le1$, $\eta=\delta^{3/2}$, and an even number $M=2m$ of cells. The noise is $g=(g_l)_{l\ge0}$, independent standard normal, and $S(k)=\sum_{l<k}g_l$. The cell $l$ lies between the points $l$ and $l+1$. For $i<j$ let $n=j-i$ and
$$c_0(i,j)=\frac{\eta^2n^3}{12}+\frac{(S(j)-S(i))^2}n .$$
This is `modelCost 1 1 δ g i j`. For a cost $c$ let $\mathrm{opt}(c)$ be the least cost of a chain from $0$ to $M$ (`opt c M`). Then $\mathbb E\,\mathrm{opt}(c_0)=$ `modelRisk 1 1 δ M`. The chains on even points give the mesh $2\delta$: $\mathbb E\,\mathrm{opt}(c_0(2\cdot,2\cdot))_m=$ `modelRisk 1 1 (2δ) m`.

**Proposition 1.** There are $K$ and $\delta_0>0$ with $\varphi(\frac1{2\delta})\le\varphi(\frac1\delta)+K\sqrt\delta$ for $0<\delta\le\delta_0$.

*The theorem follows.* For $r\ge r_0$ this gives $\varphi(r)\le\varphi(2r)+Kr^{-1/2}$. Sum over $r,2r,4r,\dots$, and use $\varphi(2^jr)\to C$. For $1\le r<r_0$ use $\varphi(r)\le r+1$.

## 2. Chains and sums

For a cost $c$ let $p(j)$ be the least $i<j$ with $\mathrm{opt}(c)_j=\mathrm{opt}(c)_i+c(i,j)$. The *optimal chain* is $M,p(M),p(p(M)),\dots,0$. For a function $f$ of a bin and a function $h$ of two neighbouring bins let
$$T(f)=\sum_{\text{bins}}f(i,j),\qquad U(h)=\sum_{\text{interior knots}}h(i,k,j),$$
where $i,j$ are the neighbours of $k$. In Lean both are defined by recursion along $p$:
$$T_0=0,\ T_j=T_{p(j)}+f(p(j),j),\qquad U_j=U_{p(j)}+h(p(p(j)),p(j),j)\ \text{ if }p(j)>0,\ \text{else }0 .$$
Everything below is a one-step induction. For an interior knot write $n=k-i$, $n'=j-k$, $\lambda=n+n'$, $s,s'$ for the slopes $\frac{S(k)-S(i)}n$, $\frac{S(j)-S(k)}{n'}$ and $\kappa=s'-s$.

* (2.1) $T(c)=\mathrm{opt}(c)$, and $\mathrm{opt}(c')\le T(c')$ for every other cost $c'$.
* (2.2) $c(i,k)+c(k,j)\le c(i,j)$ at every interior knot. Proof: $\mathrm{opt}_j\le\mathrm{opt}_i+c(i,j)$, and $\mathrm{opt}_j=\mathrm{opt}_i+c(i,k)+c(k,j)$.
* (2.3) $T(n)=M$, $U(\lambda)\le2M$, and $U(f(i,k)+f(k,j))\le2T(f)$ for $f\ge0$. Also $U(\lambda^3)\le8T(n^3)$.
* (2.4) For numbers $x_k$ with $x_0=x_M=0$: $T\bigl(s_{ij}(x_j-x_i)\bigr)=-U(\kappa x_k)$. The same holds with $s^2$ in place of $s$. Also $T(\frac{x_i^2+x_j^2}n)=U\bigl(x_k^2(\frac1n+\frac1{n'})\bigr)$.

## 3. Penalty and tax

Let $A=4$. The *tax flag* is $\chi_0=0$ and $\chi_k=1$ if $|g_{k-1}|>A$, else $0$. Put
$$c_1(i,j)=c_0(i,j)+\frac1n+\eta n(\chi_i+\chi_j).$$

**Lemma 2 (optimal knots).** At the interior knots of the optimal chain of $c_1$
$$nn'\ge\frac1{2\eta},\qquad|\kappa|\le\tfrac32\eta\lambda,\qquad\frac1n+\frac1{n'}\le2\eta\lambda .$$

*Proof.* In (2.2) the cubes give $\frac{\eta^2}4nn'\lambda$, the squares $\frac{nn'}\lambda\kappa^2$, the penalty $\frac1n+\frac1{n'}-\frac1\lambda\ge\frac34\frac\lambda{nn'}$. The taxes of $i$ and $j$ rise by $\eta(n'\chi_i+n\chi_j)\le\eta\lambda$ if $k$ is removed, and the tax of $k$ falls. So
$$\frac{nn'}\lambda\kappa^2+\frac34\frac\lambda{nn'}\le\frac{\eta^2}4nn'\lambda+\eta\lambda .$$
With $x=\eta nn'$ this gives $\frac34\le\frac{x^2}4+x$, so $x\ge\frac12$. Then $\kappa^2\le\frac{\eta^2\lambda^2}4+\frac{\eta\lambda^2}{nn'}\le\frac94\eta^2\lambda^2$. The third claim is $\frac{\lambda}{nn'}\le2\eta\lambda$. $\square$

**Lemma 3 (the price).** $\mathrm{opt}(c_1)\le\mathrm{opt}(c_0)+(2+2\sqrt3)\eta M+\frac1M$ for every $g$.

*Proof.* The tax is at most $2\eta n$ per bin, in total $2\eta M$. For the penalty let $c^e=c_0+\frac en$ and $v(e)=\mathrm{opt}(c^e)$ for $e>0$. As in Lemma 2, at the interior knots of the optimal chain of $c^e$ we have $\frac34e\frac\lambda{nn'}\le\frac{\eta^2}4nn'\lambda$. So $nn'\ge\sqrt{3e}/\eta$ and $\frac1n+\frac1{n'}\le\frac{\eta\lambda}{\sqrt{3e}}$. Hence $T(\frac1n)\le\frac1M+U(\frac1n+\frac1{n'})\le\frac1M+\frac{2\eta M}{\sqrt{3e}}$. The first term is for the chain with one bin. By (2.1)
$$v(4e)\le v(e)+3e\,T(\tfrac1n)\le v(e)+\frac{3e}M+2\sqrt{3e}\,\eta M .$$
Sum over $e=4^{-1},\dots,4^{-J}$: $v(1)\le v(4^{-J})+\frac1M+2\sqrt3\,\eta M$. Finally $v(4^{-J})\le v(0)+4^{-J}M$, and $J\to\infty$. $\square$

## 4. Rounding

Take the optimal chain of $c_1$ and $F=T(c_0)$. So $F\le\mathrm{opt}(c_1)$.

**Lemma 4.** Let $M^2\ge\frac1{2\eta}$. Then
$$\mathrm{opt}(c_0(2\cdot,2\cdot))_m\le F+K\eta\,U(\lambda g_{k-1}^2)+K\bigl(\eta M+\delta^2M+\delta F\bigr).$$

*Proof.* Move every odd knot one step to the left: $k\mapsto k+u_k$ with $u_k=-1$ for odd $k$, else $0$. The value there differs by $x_k=-g_{k-1}1_{k\text{ odd}}$. We have $u_0=u_M=x_0=x_M=0$. The new cost is at most the sum over the old bins of $c_0(i+u_i,j+u_j)$. A bin whose two ends meet has the cost $0$. For one bin let $\Delta u=u_j-u_i$, $\Delta x=x_j-x_i$, $\hat n=n+\Delta u$ and $z=\Delta x-s\Delta u$. Then in all cases, also for $\hat n=0$ with $\frac{z^2}0=0$,
$$\frac{\hat S^2}{\hat n}-\frac{S^2}n=2s\Delta x-s^2\Delta u+\frac{z^2}{\hat n}.$$
Since $\hat n$ is even, $\hat n=0$ or $\hat n\ge\frac n2$. Now sum, with (2.4) and Lemma 2.

* $T(2s\Delta x)=-2U(\kappa x)\le3\eta U(\lambda|x|)\le\frac32\eta U(\lambda(1+x^2))$.
* $T(\frac{z^2}{\hat n})\le T(8\frac{x_i^2+x_j^2}n+4\frac{s^2}n)$. The first part is $8U(x^2(\frac1n+\frac1{n'}))\le16\eta U(\lambda x^2)$.
* *The second part.* Let $P=ns^2$ be the square term of a bin. A bin with $n^2\ge\frac1{2\eta}$ has $\frac{s^2}n=\frac P{n^2}\le2\eta P$. A shorter bin is not the only one. It has a neighbour with $nn'\ge\frac1{2\eta}$, and $|s|\le|s'|+\frac32\eta\lambda$. So $\frac{s^2}n\le\frac{2P'}{nn'}+\frac{9\eta^2\lambda^2}{2n}\le4\eta P'+9\eta^3\lambda^3$. In total $T(\frac{s^2}n)\le K\eta T(P)+K\eta^3U(\lambda^3)\le K\eta F$, since $\eta^2U(\lambda^3)\le8\eta^2T(n^3)\le96F$.
* $T(-s^2\Delta u)=U((s'^2-s^2)u_k)\le\frac32\eta U(\lambda|s+s'|)$. Let the bin with $n',s'$ be the longer one. Then $|s+s'|\le2|s'|+\frac32\eta\lambda$ and $\lambda|s'|\le2n'|s'|\le P'+n'$. So this is at most $3\eta(2F+2M)+\frac94\eta^2U(\lambda^2)$.
* *Cubes.* $\frac{\eta^2}{12}(\hat n^3-n^3)\le\frac7{12}\eta^2n^2$.
* $\eta^2n^2=\delta^3n^2\le\frac12(\delta\,\eta^2n^3+\delta^2n)$, and the same for $\lambda$. So $\eta^2T(n^2)+\eta^2U(\lambda^2)\le K(\delta F+\delta^2M)$.

Finally $\eta\le\delta$. $\square$

## 5. The comparison with a fresh path

Let $k$ be a point, $R\ge1$ and $R\le k$, $k+R\le M$. The *window* consists of two blocks of cells, $[k-R,k)$ and $[k,k+R)$. Let $h$ be a second path, independent of $g$. In each block let $\bar g$, $\bar h$ be the means and
$$Z_l=\bar g+h_l-\bar h,\qquad h'_l=\bar h+g_l-\bar g .$$
Outside the window $Z=g$, $h'=h$. The map $(g,h)\mapsto(Z,h')$ is an involution.

**Lemma 5 (swap).** $(Z,h')$ has the same law as $(g,h)$.

*Proof.* On one block the map is $(x,y)\mapsto(\bar x+y-\bar y,\ \bar y+x-\bar x)$. It is linear and preserves $|x|^2+|y|^2$. So it preserves the standard normal law on $\mathbb R^{2R}$. $\square$

$Z$ has the same sums as $g$ at all points that are not inside a block. In particular $S^Z(k)=S(k)$.

**Lemma 6 (one taxed knot).** Suppose the optimal chain of $c_1^g$ has the interior knot $k$ with neighbours $i\le k-R$ and $j\ge k+R+1$, and $\chi_k(g)=1$, $\chi_k(Z)=0$. Let $H\ge|S(q)-S^Z(q)|$ for all $q$. Then
$$\lambda_k(g)\le(3+6H^2)\,\Lambda_k(Z),\qquad\Lambda_k(Z)=U^Z\bigl(\lambda_q1\{k-R<q\le k+R\}\bigr),$$
where $U^Z$ is the sum along the optimal chain of $c_1^Z$.

*Proof.* Use the chain of $g$ for $Z$. All bins but the two at $k$ have the same cost for both paths. The two at $k$ lose the tax of $k$. So
$$\mathrm{opt}(c_1^Z)\le\mathrm{opt}(c_1^g)-\eta\lambda_k(g).$$
Now use the chain of $Z$ for $g$. Let $x_q=S(q)-S^Z(q)$. This is $0$ unless $k-R<q<k+R$. The flags differ only for $k-R<q\le k+R$, so not at $0$ or $M$. By (2.4) and Lemma 2 for $Z$
$$\mathrm{opt}(c_1^g)-\mathrm{opt}(c_1^Z)\le-2U^Z(\kappa x)+U^Z\bigl(2x^2(\tfrac1n+\tfrac1{n'})\bigr)+U^Z(\eta\lambda1_{\text{window}})\le\eta\,(3H+4H^2+1)\,\Lambda_k(Z).$$
Add the two, and use $3H+4H^2+1\le3+6H^2$, which is $2H^2-3H+2\ge0$. $\square$

The factor $\eta$ cancels. This is the point of the tax.

## 6. Taxed knots are rare

**Proposition 7.** There are $K,\delta_0$ with
$$\mathbb E\,U(\lambda g_{k-1}^2)\le K\Bigl(M+\frac1\delta\mathbb EF\Bigr)\qquad(\delta\le\delta_0,\ \text{all }M).$$

*Scales.* Let $L\ge1$ with $2^{16L}\le\frac1\delta<2^{16(L+1)}$ and $\delta_0=2^{-16}$. For $1\le m\le L$ let $R_m=16^m$. The path is *calm at level $m$* at $k$ if the sums of $g$ over $[k-R_m,k)$ and $[k,k+R_m)$ are at most $4\cdot8^m$ in absolute value. Otherwise it is *wild at level $m$*. Both words are used only for $R_m\le k\le M-R_m$, where the window lies in $[0,M]$.

*Cases.* Let $k$ be an interior knot. One of these holds.

1. $|g_{k-1}|\le4$.
2. $\delta\lambda>2^L$ and $|g_{k-1}|\le2^L$.
3. $|g_{k-1}|>2^L$, or $R_L\le k\le M-R_L$ and $k$ is wild at level $L$.
4. $\chi_k=1$, $\delta\lambda\le2^L$, the window of level $L$ lies in $[0,M]$, and there is a least $m\in[1,L]$ at which $k$ is calm. If $m\ge2$, then $k$ is wild at level $m-1$.

These are all cases. If 1, 2 and 3 fail, then $\delta\lambda\le2^L$. The bound for $n$ and $n'$ in case 4 puts the window of level $L$ inside $[0,M]$, and $k$ is calm at level $L$.

*Case 1* gives at most $16U(\lambda)\le32M$.

*Case 2.* $\lambda g_{k-1}^2\le\lambda4^L\le\delta^2\lambda^3$. The sum is at most $\delta^2U(\lambda^3)\le8\delta^2T(n^3)\le\frac{96}\delta F$, since $\delta^3=\eta^2$.

*Case 3.* $\delta\lambda g_{k-1}^2\le\delta^2\lambda^2+g_{k-1}^4$, and $\delta^2\lambda^2\le\delta\lambda+\delta^3\lambda^3$. So the sum is at most
$$2M+\frac{96}\delta F+\frac1\delta\sum_{k=1}^{M}g_{k-1}^41\{k\text{ is bad}\}.$$
Here bad means the condition of case 3. The probability of it is at most $2e^{-4^L/2}+4e^{-8\cdot4^L}\le K2^{-32(L+1)}\le K\delta^2$. By the inequality of Cauchy and Schwarz the last sum has mean at most $\frac1\delta M\sqrt{105}\sqrt{K\delta^2}\le KM$.

*Case 4.* Fix $m$, and write $R=R_m$. By Lemma 2 $n\ge\frac1{2\eta\lambda}\ge\frac{\delta}{2\eta2^L}=\frac1{2\sqrt\delta\,2^L}\ge\frac12 2^{7L}\ge16^L+1$, and the same for $n'$. So the window is inside $[0,M]$ and the neighbours of $k$ are as in Lemma 6. Fix $k\in[R,M-R]$.

*The fresh path is good.* Let $q_h=\sum_{\text{window}}h_l^2$ and
$$\mathcal B=\{q_h\le8R,\ |h_{k-1}-\bar h|\le2\}.$$
Then $\mathbb P(\mathcal B)\ge\frac12$, by Chebyshev, since the means are $2R$ and at most $1$. If $k$ is calm, then $|\bar g|\le4\cdot8^m/16^m\le2$. So on $\mathcal B$ we have $|Z_{k-1}|\le4$, that is $\chi_k(Z)=0$.

*The difference of the paths.* $S-S^Z$ is a partial sum of $(g_l-\bar g)-(h_l-\bar h)=(h'_l-\bar h')-(h_l-\bar h)$ in a block. So $H^2\le2R(q_{h'}+q_h)$, and on $\mathcal B$
$$3+6H^2\le100R^2(1+q_{h'}).$$
Also $g_{k-1}=\bar Z+h'_{k-1}-\bar h'$ and $|\bar Z|=|\bar g|\le2$, so $g_{k-1}^2\le8(1+q_{h'})$.

*The mean.* Let $E_m(g)$ be the event of case 4 at $k$ with the level $m$. By Lemma 6 for every $g\in E_m$
$$\lambda_kg_{k-1}^2\le2\,\mathbb E_h\Bigl[1_{\mathcal B}\,800R^2(1+q_{h'})^2\,\Lambda_k(Z)\,1\{Z\text{ calm at }m,\ g\text{ wild at }m-1\}\Bigr].$$
Calm at $m$ is the same for $g$ and $Z$. Take the mean over $g$ and use Lemma 5: replace $(Z,h')$ by $(g,h)$. Then $g$ on the right becomes $Z$. So
$$\mathbb E[\lambda_kg_{k-1}^21_{E_m}]\le1600R^2\ \mathbb E_g\Bigl[\Lambda_k(g)\,1\{g\text{ calm at }m\}\ \mathbb E_h\bigl[(1+q_h)^21\{Z\text{ wild at }m-1\}\bigr]\Bigr].$$

*The inner mean.* For $m\ge2$ let $R'=16^{m-1}$. If $g$ is calm at $m$, the sum of $Z$ over the first $R'$ cells of $[k,k+R)$ is $R'\bar g+\sum h_l-R'\bar h$, with $R'|\bar g|\le2\cdot8^{m-1}$. If $Z$ is wild there, then $|\sum h_l|\ge8^{m-1}$ or $R'|\bar h|\ge8^{m-1}$. These are normal variables with variance at most $R'=16^{m-1}$. The other block is the same. So the probability is at most $p_m=8e^{-4^{m-1}/2}$. Put $p_1=1$. Since $\mathbb E(1+q_h)^4\le KR^4$, the inner mean is at most $KR^2\sqrt{p_m}$.

*The sum over the points.* Each $q$ lies in at most $2R$ of the windows $(k-R,k+R]$. So $\sum_k\Lambda_k(g)\le2R\,U(\lambda)\le4RM$ for every $g$. Case 4 gives at most
$$K M\sum_{m\ge1}16^{5m}\sqrt{p_m}\le KM .\qquad\square$$

## 7. End of the proof of Proposition 1

Let $\delta\le\delta_0$. By `gridC_tendsto` and `phi_le_two` $\mathbb E\,\mathrm{opt}(c_0)\le3\delta M$ for large $M$, since $\varphi(\frac1\delta)\le2\varphi(1)<3$. By Lemma 3 $\mathbb EF\le\mathbb E\,\mathrm{opt}(c_1)\le K\delta M$. So Proposition 7 gives $\mathbb EU(\lambda g_{k-1}^2)\le KM$. Now Lemma 4 and Lemma 3 give
$$\mathbb E\,\mathrm{opt}(c_0(2\cdot,2\cdot))_m\le\mathbb E\,\mathrm{opt}(c_0)+K\eta M+K\delta^2M+\tfrac1M .$$
Here $\delta^2\le\eta$. Divide by the length $\delta M$ and let $M\to\infty$. Since $\frac\eta\delta=\sqrt\delta$, this is Proposition 1. $\square$

## 8. Checks

* *Logarithms.* There is none. The bad event of case 3 is counted per point, so $M\to\infty$ is allowed for fixed $\delta$. The levels end at $L\approx\frac1{16}\log_2\frac1\delta$, but the series in case 4 converges without this.
* *No circle.* Case 2 and 3 use $\mathbb EF\le K\delta M$, which comes from Lemma 3 and the bound for $\varphi$ only.
* *Lemma 6 needs nothing about the chain of $Z$* beyond Lemma 2. It may have many knots in the window, or knots close to each other.
* *The flag of the right end of the window.* The cell $k+R-1$ is in the window, so $\chi_{k+R}$ may change. This is why $j\ge k+R+1$ is required.
* *Numbers.* About 380 pairs of paths with $M\le240$: Lemma 2 (least $\eta nn'$ is $1.04$, largest $\frac{|\kappa|}{\eta\lambda}$ is $0.65$), Lemma 3 (largest constant $2.0$, the claim is $5.5$), Lemma 6 (largest ratio $0.29$, the claim is $1$), and Lemma 4 with explicit constants (ratio at most $0.02$). No violation. This tests the algebra, not the probability bounds of section 6.

## 9. Files

| File | Content |
|---|---|
| `Basic.lean` | Section 2: chain, $T$, $U$, (2.1) to (2.4), measurability |
| `UpperCost.lean` | Lemmas 2 and 3 |
| `UpperRound.lean` | Lemma 4 |
| `UpperSwap.lean` | Lemma 5 for one block |
| `UpperCompare.lean` | Lemma 6 for a general second path |
| `UpperFresh.lean` | The fresh path on two blocks, its law, Lemma 6 for it |
| `UpperTail.lean` | Moments and tails, the event $\mathcal B$ |
| `UpperRare.lean` | Case 4 for one knot and one level |
| `UpperLevels.lean` | The inner mean, the sum over the points |
| `UpperPoint.lean` | The four cases for every path, the bad points |
| `UpperMean.lean` | Proposition 7 |
| `UpperMain.lean` | Section 7 and the theorem |

Lean differs from the text in these constants and tails:

* The tax flag is 1 if $|g_{k-1}|>8$, not 4, and $\mathcal B$ has $|h_{k-1}-\bar h|\le4$, not 2. Case 1 gives at most $128M$.
* The tails come from the moments of order 32 and 64, not from an exponential bound. So $p_m\le K2^{-64(m-1)}$ and $\mathbb P(\text{bad})\le K2^{-32L}$, and both are enough.
* The products in case 3 and in the inner mean are bounded by $2xy\le ax^2+\frac{y^2}a$, not by Cauchy and Schwarz.

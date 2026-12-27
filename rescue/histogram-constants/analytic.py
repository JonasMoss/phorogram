from pathlib import Path
p=Path('oracle/notes/brownian-constant.md')
s=p.read_text().replace('0.11511','0.11826').replace(r'\frac{189}{123904}',r'\frac{27}{4096\,KJ}')
s=s.replace('The same smoothing problem works',r"""Here $\lambda=33/40$,
$$
 K=32/7+1/2-\pi^2/12,\qquad
 J=\frac{12}{\lambda}\int_0^1\frac{p^2(1-p)^2}{1-\lambda(p^2+(1-p)^2)}\,dp .
$$

The same smoothing problem works""")
i=s.index("The key estimate, uniform")
j=s.index("To compute the mean of the infimum",i)
s=s[:i]+r"""It suffices to find a constant $D$ such that, for every $b>0$,
$$
 \mathbb E D_v\le b^{-2}\mathbb E B+D b^2 T .\tag{*}
$$
Indeed, take partitions within 1 of the optimum, chosen measurably using rational internal knots. Divide by $T$ and pass to the limit. Then $C\ge b/2-Db^4$. Optimizing at $b^3=1/(8D)$ gives $C^3\ge27/(4096D)$.

We prove (*) with $D=KJ$. At a deterministic time $t$, let $u,w$ be the distances back and forward to the ends of its bin. Extend $W$ to the line. The paths $X(s)=W(t-s)-W(t)$ and $Y(s)=W(t+s)-W(t)$, $s\ge0$, are independent Brownian motions. Write
$$
 A_X(d)=\sup_{s\ge0}(X(s)-ds),\quad F_X(d)=A_X(d)^2 .
$$
Let $H>0$, $0<d<H$, $l=u+w$, $p=w/l$, $k=p(1-p)$ and $S=p^2+(1-p)^2$. The positive part of $v(t)-W(t)$ is at most
$$
 p A_X(d)+(1-p) A_Y(H-d)+Hlk
 \le \sqrt{\frac{F_X(d)+F_Y(H-d)}{\lambda}+\frac{H^2 l^2 k^2}{1-\lambda S}}.
$$
Use Cauchy–Schwarz with unit vector $(\sqrt\lambda\,p,\sqrt\lambda\,(1-p),\sqrt{1-\lambda S})$. The estimate holds simultaneously for all $u,w$. Write $M_+$ for the infimum of $F_X(d)+F_Y(H-d)$ over $d$. For the negative part define $M_-$ in the same way with $-X,-Y$. Thus
$$
 (v(t)-W(t))^2\le \frac{\max(M_+,M_-)}{\lambda}+\frac{H^2 l^2 k^2}{1-\lambda S}.
$$
We can vary the charge in the last term with the position in the bin. Its integral over all bins is exactly $\lambda J H^2 B$. The choice $\lambda<1$ reduces the charge near bin ends.

"""+s[j:]
i=s.index('We can deduct some of the overlap')
j=s.index('### Upper bound',i)
s=s[:i]+r"""To deduct the overlap of the two signs, use Brownian time inversion $\widetilde X(s)=sX(1/s)$ and likewise for $Y$. The resulting processes are independent Brownian motions by their covariances. If $M_+\le x^2$, $x>0$, the minimizing drift has $A_X(d)\le x$ and $A_Y(H-d)\le x$. It exists since both zero-drift suprema are infinite. Inverting the inequalities gives
$$
 A_{\widetilde X}(x)+A_{\widetilde Y}(x)\le H .
$$
Apply the same implication for the other sign. At each fixed $x$, the four inverted maxima have the joint law of $(P,Q,R,S')/x$ where $(P,R)=(A_X(1),A_{-X}(1))$ and $(Q,S')$ is an independent copy. Integrating the joint tail gives
$$
 H^2\mathbb E\min(M_+,M_-)\ge\mathbb E\min((P+Q)^2,(R+S')^2).
$$

Each marginal is exponential of rate two. For fixed $Q,S'$ the chance of exceeding two thresholds simultaneously is at least the positive part of the sum of the marginal probabilities minus one. All these bounds are attained together by taking $P=-\log U/2$, $R=-\log(1-U)/2$ with $U$ uniform. This replacement can therefore only reduce the expectation. Repeat on the other side with an independent uniform. The smaller sum is the one using $u,v$ when $u+v\ge1$, so the resulting expectation is
$$
 \frac12\int_{u+v\ge1,\ 0<u,v<1}(\log u+\log v)^2\,du\,dv
 =\frac{\pi^2}{12}-\frac12.
$$
Each log square integrates to $1/4$. For the product subtract the integral on the complementary triangle from one, differentiating $\Gamma(a)\Gamma(b)/\Gamma(1+a+b)$ in both parameters at $a=b=1$.

Consequently $\mathbb E\max(M_+,M_-)\le K/H^2$. Integrate and choose $\lambda J H^2=b^{-2}$ to get (*). For the [arithmetic check](../sim/constc/bound.py), polynomial division and $y=2p-1$ give
$$
 \lambda J/12=\frac1{12\lambda}-\frac{1-\lambda}{4\lambda^2}
 +\frac{(1-\lambda)^2}{4\lambda^2}\frac{2}{2-\lambda}
 \sum_{j\ge0}\frac{(\lambda/(2-\lambda))^j}{2j+1}.
$$
After twenty terms bound the remaining denominators below by 41.

"""+s[j:]
p.write_text(s)
for letter in ['oracle/notes/constant-c.md','oracle/sim/constc/bound.py','oracle/entries/oracle-loss.md']:
 p=Path(letter)
 s=p.read_text().replace("0.00965","0.01005").replace("0.11511","0.11826")
 s=s.replace('lower_cube = F(189,123904)',"""lam = F(33,40)
r = lam/(2-lam)
series_hi = sum(r**j/(2*j+1) for j in range(20)) + r**20/(41*(1-r))
I_hi = 1/(12*lam)-(1-lam)/(4*lam**2)+(1-lam)**2/(4*lam**2)*2/(2-lam)*series_hi
J_hi = 12*I_hi/lam
K_hi = F(32,7)+F(1,2)-pi_lo**2/12
lower_cube = 27/(4096*K_hi*J_hi)""")
 p.write_text(s)

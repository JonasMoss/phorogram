from pathlib import Path
scratch=Path('/workspace/scratch/upb')
path=Path('oracle/notes/brownian-constant.md')
s=path.read_text()
base=(scratch/'baseline.md').read_text()
noise,rank=(scratch/'noise.md').read_text().split("### Strengthening")
weight,cert=base.split('### Certificate')
weight=weight.replace(r'For $z=1-8/(3\pi)$,',r'Put $z=1-8/(3\pi)$ and $\beta=4/(3\pi)$. Then').replace(r':=3\sigma(s)\sigma(u)(1-z+z\rho^2).',r':=\sigma(s)\sigma(u)\big[8/\pi+\beta\rho^2+(3z-\beta)\rho^4\big].')
weight=weight.replace(r'The covariance multiplies the squared coefficients by $\rho^j\le\rho^2$.',r"""The covariance multiplies the squared coefficients by $\rho^j$. By rotation invariance the degree-two projection of the norm of a standard Gaussian triple $N$ is proportional to $|N|^2-3$. Its squared norm is $\beta$ since $\mathbb E[|N|(|N|^2-3)]=\sqrt{8/\pi}$ and $\mathbb E(|N|^2-3)^2=6$. For the remaining degrees use $\rho^j\le\rho^4$. This also bounds the covariance from below by $\beta\sigma(s)\sigma(u)\rho^2$.""")
weight=weight.replace(r'Thus each rectangle needs only the integrals of $\sigma,H$',r'For the $\rho^4$ term replace $H(y)$ by $H_4(y)=H(y)S(y)/S(1-y)$. Thus each rectangle needs only the integrals of $\sigma,H,H_4$').replace('The function $H$ is convex as a product of positive increasing convex factors, so integrate its secant as an upper bound. The cell ending at one never needs $H$.',r"""The functions $H,H_4$ are products of positive increasing convex factors, so integrate their secants as upper bounds. In particular $S(1-y)^{-a}$ is log-convex for $a>0$. The cell ending at one never needs either function.""")
noise=noise.replace(r'Use $G=K_0$, so $J=\langle e,Ge\rangle$ by $(Ge)'+chr(39)+r'=D-Z$. ','')
noise=noise[:noise.index('**The odd tilt.**')]+r"""**The odd tilt.** By the Hermite bounds above,
$$
 \beta\rho^2\le\frac{\operatorname{Cov}_x(e(s),e(u))}{\sigma(s)\sigma(u)}
 \le 3z\rho^2.
$$
"""+noise[noise.index("Nonnegative covariance"):]
cert=cert.replace('The certificate gives $b<0.062483$ and $q<0.219699$. The unrounded bounds give $C<0.273048$ before any internal split.',r"""Run `python3 oracle/sim/constc/excursion.py` with `python-flint==0.9.0`. With the reflection estimate the certificate gives
$$ b<0.062330,\qquad q<0.219178. $$
Using (3) unchanged still gives $q<0.219699$, enough for the quarter threshold in section 3d.""")
a=s.index('### A lower estimate for the weight')
b=s.index('### Long gaps',a)
c=s.index('### Certificate',b)
d=s.index('## 3c.',c)
s=s[:a]+weight+noise+s[b:c]+'### Certificate'+cert+'\n'+s[d:]
s=s.replace('**Computer-assisted.** $C<0.274892$. Two AI agents [refereed this section independently](../reviews/histogram-constants.md).','**Computer-assisted.** The unrefined construction gives $C<0.272394$. AI agents [reviewed the argument and the moment bounds](../reviews/histogram-constants.md).')
path.write_text(s)

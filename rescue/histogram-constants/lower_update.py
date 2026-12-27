from pathlib import Path
p=Path('oracle/notes/brownian-constant.md')
s=p.read_text().replace(r'0.11297 < \left(\frac{189}{131072}\right)',r'0.11511 < \left(\frac{189}{123904}\right)').replace(r'\frac{16T}{7a}',r'\frac{121T}{56a}')
s=s.replace("Take the infimum over $d$. For the negative part use $-X,-Y$. Only one sign needs the term $auw$. Its integral is $2aB$.",r"""Write $M_+$ for the infimum of $F_X(d)+F_Y(H-d)$ over $d$. For the negative part define $M_-$ in the same way with $-X,-Y$. Only one sign is active, so
$$
 (v(t)-W(t))^2\le auw+\max(M_+,M_-).
$$
The integral of $auw$ is $2aB$.""")
start=s.index("The expected infimum for one sign")
end=s.index("### Upper bound",start)
s=s[:start]+r"""Thus $\mathbb E M_\pm=(1+3\cdot3/7)/H^2=16/(7H^2)$ for each sign.

We can deduct some of the overlap between signs. Monotonicity gives $M_\pm\ge F_{\pm X}(H)+F_{\pm Y}(H)$. Pair opposite signs on **different** sides of $t$ to retain independence within each minimum:
$$
 \min(M_+,M_-)\ge
 \min(F_X(H),F_{-Y}(H))+\min(F_Y(H),F_{-X}(H)).
$$
Each minimum on the right is the square of an exponential of rate $4H$, with mean square $1/(8H^2)$. Thus
$$
 \mathbb E\max(M_+,M_-)\le (32/7-1/4)/H^2=121/(56a).
$$
Integrating proves (*). Now take $b^2=1/(2a)$ and use measurable partitions within 1 of the optimum. Division by $T$ and passage to the limit give
$$
 C\ge\frac{1}{2\sqrt{2a}}-\frac{121}{112a^2}.
$$
Maximize at $a^{3/2}=121\sqrt2/14$.

"""+s[end:]
p.write_text(s)
for name in ['oracle/notes/constant-c.md','oracle/sim/constc/bound.py','oracle/entries/oracle-loss.md']:
    p=Path(name)
    p.write_text(p.read_text().replace("0.00938","0.00965").replace("189,131072","189,123904").replace("0.11297","0.11511"))

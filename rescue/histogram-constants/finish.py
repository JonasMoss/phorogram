from pathlib import Path
p=Path("oracle/entries/oracle-loss.md")
p.write_text(p.read_text().replace('$C<0.280$', '$C<0.274892$'))
p=Path("oracle/notes/brownian-constant.md")
s=p.read_text().replace("C < 0.275 .", "C < 0.274892 .").replace("$C<0.275$","$C<0.274892$").replace("Pair opposite signs on **different** sides of $t$ to retain independence within each minimum:", "Pair opposite signs on **different** sides of $t$ to retain independence within each minimum. This gives").replace(r"\mathbf1_",r"\mathbf{1}_")
s=s.replace("Run `python3 oracle/sim/constc/excursion.py` with `python-flint==0.9.0`. This gives $b<0.063637$, $q<0.219908$ and $C<0.274892$.","Run `python3 oracle/sim/constc/excursion.py` with `python-flint==0.9.0`. The separate checks give $b<0.063637$ and $q<0.219908$. Substituting the **unrounded** interval enclosures in $3(bq^2/4)^{1/3}$ gives $C<0.274892$.")
p.write_text(s)
p=Path('oracle/sim/constc/README.md')
s=p.read_text().replace('| `bound.py` | arithmetic for section 4 and the smoothing bounds for $C$ |','''| `bound.py` | arithmetic for section 4 and the smoothing bounds for $C$ |
| `excursion.py` | interval proof of the [excursion upper bound for $C$, section 3b](../../notes/brownian-constant.md). Run `python3 excursion.py` with `python-flint==0.9.0` |''')
p.write_text(s)
p=Path("oracle/sim/constc/excursion.py")
s=p.read_text().replace("by an Arb ball including its endpoints. No sampled quadrature values.","by an Arb ball including its endpoints or bounded using monotonicity.").replace("ctx.prec = 100", '''if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")

ctx.prec = 100''').replace("    # For both subtractions x = sqrt(t). Omit a small initial","    # Both subtractions use a square substitution. Omit a small initial")
p.write_text(s)
p=Path("oracle/reviews/histogram-constants.md")
s=p.read_text().replace('The last section gives their independent follow-up reviews of the stronger bounds.', 'The follow-up reviews cover the stronger bounds.').replace('## Follow-up on the two improvements','## Follow-up on the two improvements at `92d265cd`')
p.write_text(s)


from pathlib import Path
p=Path('oracle/notes/brownian-constant.md')
s=p.read_text().replace('0.11826 < C < 0.274892 .','0.125781 < C < 0.274892 .')
i=s.index('The lower bound is **Paper**')
j=s.index('Sections 2 and 3',i)
s=s[:i]+"""Both endpoints are **Computer-assisted**. Section 3c bounds every possible
chord at a fixed time to obtain the lower bound. Section 3b constructs
a partition for the upper bound. Section 3a gives analytic bounds (**Paper**).
AI agents [reviewed the proofs](../reviews/histogram-constants.md).
No human has read this.
"""+s[j:]
s=s.replace("No human has read this. The [certificate]", "Three AI agents [reviewed the argument](../reviews/histogram-constants.md). No human has read this. The [certificate]")
s=s.replace('The two ends may be chosen using the whole path. Brownian scaling gives',r'The two ends may be chosen using the whole path. The error at a knot is zero and is covered by taking a limit. Rescaling both distances by $1/\alpha$ gives')
s=s.replace("This measure has mass one by change of variable.","The difference is strictly decreasing, locally Lipschitz and onto the line, so the measure has mass one by change of variable.")
s=s.replace('The first equality is the bounded solution','The first transform is the bounded solution').replace('then applies the product rule to $df=d(z+2x)$','then applies the product rule to $d(z) f(z,x)=d(z+2x)$')
s=s.replace(r'Taking $2\alpha=b^{-2}$ in (*) of section 3a gives',r'Take $2\alpha=b^{-2}$. This gives (*) with $D=2K_*$. Applying the Fourier inequality of section 3a with this remainder gives')
p.write_text(s)
p=Path('oracle/notes/constant-c.md')
s=p.read_text().replace(r'| C | $c<2\gamma$',r'''| C | $c>0.01103$ | Computer-assisted, Proposition 9 with the parabolic lower bound on $C$ |
| C | $c<2\gamma$''')
s=s.replace('**Simulation.** Inserting the lower endpoint $0.2075$',r'''**Computer-assisted.** Using $C^3>27/13568$ from [section 3c](brownian-constant.md) in Proposition 9 gives $c>0.01103$. The same arithmetic check uses this rational bound after the [chord certificate](../sim/constc/chord.py).

**Simulation.** Inserting the lower endpoint $0.2075$''')
p.write_text(s)
p=Path('oracle/sim/constc/bound.py')
p.write_text(p.read_text()+"""
# Conditional on the interval certificate in chord.py.
chord_cube = F(27,13568)
assert F('0.125781')**3 < chord_cube
assert factor*down(chord_cube) > F('0.01103')
print("With the chord certificate: C > 0.125781 and c > 0.01103")
""")
p=Path('oracle/entries/oracle-loss.md')
s=p.read_text().replace('| $C<0.274892$ | Computer-assisted. [Excursion calculation, section 3b](../notes/brownian-constant.md), refereed by two AI agents |', '| $0.125781<C<0.274892$ | Computer-assisted. [Parabolic chords and excursions, sections 3c and 3b](../notes/brownian-constant.md), reviewed by AI agents |')
s=s.replace('Proposition 9 refereed by two AI agents).','Proposition 9 refereed by two AI agents). The [parabolic lower bound](../notes/brownian-constant.md) improves this to $c>0.01103$ (Computer-assisted).')
p.write_text(s)
p=Path('oracle/notes/parabolic-excursions.md')
p.write_bytes(p.read_bytes().replace(b'the Brownian note, sections 3a and 3b]',b'the Brownian note, sections 3a through 3c]'))
p=Path('CONSOLIDATION.md')
p.write_text(p.read_text().replace('Smoothing bounds (Paper) and excursion upper bound (Computer-assisted) for $C$](oracle/notes/brownian-constant.md), refereed by two AI agents.', 'Smoothing bounds (Paper) and parabolic chord and excursion bounds (Computer-assisted) for $C$](oracle/notes/brownian-constant.md), reviewed by AI agents.'))
p=Path('oracle/sim/constc/README.md')
p.write_text(p.read_text().replace('| `excursion.py` |','| `chord.py` | [Parabolic lower bound for $C$, section 3c](../../notes/brownian-constant.md). Run `python3 chord.py` with `python-flint==0.9.0` before using the last line of `bound.py` |\n| `excursion.py` |'))


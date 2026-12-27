from pathlib import Path
path=Path('oracle/sim/constc/excursion.py')
s=path.read_text()
s=s[:s.index('def lower(')]+'''def ratio(t):
    return (840+96*t)/1000


def frequency(t):
    return t*(2+t*ratio(t)).sqrt()


def trace(x):
    return (x/x.tanh()-1)/(2*x*x)


def check_tilt(n, m):
    """Enclose the mean and covariance terms on n intervals of lengths."""
    # Symmetric mesh refined at the two ends of the bridge.
    knots = [arb(j*j)/(2*m*m) for j in range(m+1)]
    mid = [(2*arb(j)+1)/(2*m) for j in range(m)]
    for i in range(n):
        a, b = 4*arb(i)/n, 4*arb(i+1)/n
        x = frequency(a)
        if i == 0:
            primitive = [s*s/2-s**3/3 for s in knots]
            h = one/18
            r = one/6
        else:
            coth = 1/x.tanh()
            c = 1/(2*x*x.sinh())
            primitive = [(s*coth-c*((2*s-1)*x).sinh())/(2*x) for s in knots]
            h = (coth+1/x-2*sum(s/(x*s).tanh() for s in mid)/m)/(2*x)
            r = trace(x)
        mean_sq = (2*sum(((knots[j+1]-knots[j])*(primitive[j+1]-primitive[j])).sqrt()
                         for j in range(m)))**2
        lhs = (1-z)*(mean_sq+b*r/(pi*pi))+z*(1+b/4)*h
        assert lhs < ratio(a)*trace(frequency(b)), (a, b, lhs)


def lower(t):
    """Lower bound for the tilt, with t the excursion duration."""
    x = frequency(t)
    h = x/x.sinh()
    return h*h.sqrt()*t.exp()/(1+t/4).sqrt()


'''+s[s.index('def upper('):]
s=s.replace('Only used from 2 to 14.', 'Only used from 5/2 to 14.').replace('    # The n cells', '    check_tilt(8192, 16)\n    # The n cells').replace('    bias_gain =', '    cut = arb(5)/2\n    bias_gain =').replace('t = 2*cell**2','t = cut*cell**2').replace('bias_gain += (4-t*t)', 'bias_gain += (cut*cut-t*t)').replace('t = 2+12*cell','t = cut+(14-cut)*cell').replace('tail += (t*t-4)', 'tail += (t*t-cut*cut)').replace('b = one/3-arb(2).sqrt()*bias_gain/(6*pi*n)+tail/(pi*n)+63*(-arb(20)).exp()/4','b = cut**2/12-cut.sqrt()*bias_gain/(6*pi*n)+(14-cut)*tail/(12*pi*n)+63*(-arb(20)).exp()/4').replace('certify(2**16)','certify(2**17)').replace('arb("0.280")','arb("0.275")')
Path('/workspace/scratch/newproof.py').write_text(s)


"""roughness: p* moves, and V_n at n = 10^4 does not. Card: cards/roughness.md"""
from lib import *
from poles import match, spike

CUSPS = [4, 2, 1.5, 1.25, 1.1]                # p* of a cusp is 1/(1-e)
ZEROS = [5, 2, 1.5, 1.2]                      # p* of a zero is 1/(1-2e)
ZIGZAGS = [.9, .8, .7]                        # p* of a zigzag is q/(q+1-r)


def zero(e, b):
    "|x-c|^e near c on both sides, and down to zero at both ends. The weights make the two slopes alike"
    return Density('I', [PLACE**2, 'beta', dict(a=1 + e, b=b), PLACE, PLACE, True], [(1 - PLACE)**2, 'beta', dict(a=1 + e, b=b), PLACE, 1 - PLACE])
def zig(p, amp, q=1., K=2000):
    "endless zigzags around a constant, from both sides into c"
    a = dict(q=q, r=1 + q - q / p, amp=amp, K=K)
    return Density('I', [PLACE, 'zigzag', a, PLACE, PLACE, True], [1 - PLACE, 'zigzag', a, PLACE, 1 - PLACE])


def rows():
    yield row('tent', 'cusp', 'inf', match(lambda w: spike(1., w, 2)), 'the same spike with straight sides: H^1, p* = inf', role='control')
    for p in CUSPS: yield row(f'spike-{p:g}', 'cusp', p, match(lambda w: spike(1 - 1 / p, w, 2)), f'a spike of finite height with exponent {1 - 1 / p:.3g}' + (', still in H^1' if p > 2 else ', not in H^1'))
    yield row('zero-inf', 'zero', 'inf', match(lambda b: zero(.6, b), 2., 4.), 'a zero with exponent 0.6: H^1, p* = inf', role='control')
    for p in ZEROS: e = (1 - 1 / p) / 2; yield row(f'zero-{p:g}', 'zero', p, match(lambda b: zero(e, b), 2., 4.), f'a zero with exponent {e:.3g}, not in H^1. The square of f is smoother than f')
    yield row('saw', 'jump', 1, match(lambda w: spike(1., w, 1)), 'one jump and straight lines: bounded variation, p* = 1')
    for b in (.05, .15, .2): yield use(f'pole-two-{b:g}', 'pole', 1 / (1 + 2 * b))
    for p in ZIGZAGS: yield row(f'zigzag-{p:g}', 'zigzag', p, match(lambda a: zig(p, a), .1, 1.99), 'bounded, with infinite variation: endless zigzags')
    for b in (.25, .35): yield use(f'pole-two-{b:g}', 'pole', 'none', role='near miss', breaks='p* > 2/3')

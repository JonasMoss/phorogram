"""python3 cover.py      which densities meet the conditions of each theorem, and which break exactly one of them. Reads the files that build.py wrote,
writes coverage.tsv, and fails if something is missing: two kinds of densities inside each theorem, a near miss for each condition that can fail, a theorem for
each density, and each pair of levels of the composites in two families"""
import csv, json, os, sys
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, 'series')]
from parts import Density, INF
import composite
from curves import NS


def read(name):
    with open(os.path.join(HERE, name)) as f: return list(csv.DictReader(f, delimiter='\t'))
def num(x): return INF if x == 'inf' else None if x in ('', 'none') else float(x)


def facts(i, d, t, m):
    "the conditions that our theorems use, for one density"
    R = json.loads(t['rough'].replace('Infinity', 'null')); unit = d['domain'] == 'I'; ps, J, beta = num(t['pstar']), num(t['J']), num(t['beta']); inside = [x for x, s, e, z in R if 0 < x < 1 and e <= 1]; df = None
    if unit:
        with np.errstate(all='ignore'): df = m.at(np.array([0., 1.]), 0.)[1]
    top = [(x, s) for x, s, e, z in R if beta and abs(e + beta) < 1e-9]; rational = lambda x: abs(float(Fraction(x).limit_denominator(1000)) - x) < 1e-15
    return dict(unit=unit, H1=t['H1'] == 'True', S=t['S'] == 'True', positive=(num(t['minf']) or 0) > 1e-12, varies=J != 0, L2=t['L2'] == 'True', tame=t['tame'] == 'True', variation=ps is not None and ps > 2 / 3, smooth=J < INF,
                C1=t['H1'] == 'True' and not inside and (not unit or all(e >= 1 for *_, e, z in R)), slopes=unit and num(t['turns']) == 0 and num(t['flat']) == 0 and not any(0 < x < 1 and e > 1 for x, s, e, z in R) and bool((np.abs(df) > 1e-9).all()),
                turns=num(t['turns']) < INF, jumpfree=t['jumps'] == '0', corners=all(e >= 1 for *_, e, z in R), jump=t['jumps'] != '0', pole=beta > 0, steep=beta > .25, quarter=beta >= .25,
                sides=all(len([1 for y, _ in top if y == x]) == 2 or rational(x) for x, _ in top), tail=t['domain'] != 'I', known=t['H1'] == 'True' or t['BV'] == 'True', manybins=num(t['B']) == INF)


SAY = dict(unit='lives on [0,1]', H1='f in H^1', S='condition (S)', positive='f > 0', varies='not piecewise constant', L2='f in L^2', tame='tame', variation='p* > 2/3', smooth='J finite', C1="f' continuous", slopes="f' nowhere 0", turns='finitely many turns',
           jumpfree='no jump', corners='no cusp, sharp zero or pole', jump='a jump', pole='a pole', steep='a pole of order above 1/4', quarter='a pole of order 1/4 or more', sides='the steepest poles two-sided or at a rational place', tail='an unbounded domain', known='H^1 or bounded variation', manybins='B infinite')
S_, E_, B_, G_, T_, A_ = '../survey.md#', '../entries/roughness.md#', '../entries/best-partition.md#', '../entries/greedy.md', '../entries/taut-string.md', '../entries/attainment.md'
# theorem, where, its conditions, and those that cannot fail alone, with the reason
THEOREMS = [
    ('limit of the best bins, before and after the data', 'survey 2.1, 2.2, 3.1, 4.1, 4.2, 7.1', ['unit', 'H1'], {}),
    ('what hindsight, lists and few bins are worth', 'survey 3.2 to 3.5, 5.1, entry best-partition 2', ['unit', 'H1', 'varies'], {}),
    ('greedy cuts of f have the rate', 'survey 5.4', ['unit', 'jumpfree', 'corners', 'turns'], {}),
    ('the critical price', 'survey 5.2. It needs two derivatives, which all of these have', ['unit', 'C1', 'positive', 'slopes'], dict(unit='the domain is part of the definition of f > 0')),
    ('CART with the best pruning', 'survey 5.3', ['unit', 'C1', 'positive', 'varies'], dict(unit='as above')),
    ('the taut string', 'survey 5.5', ['unit', 'H1', 'turns'], {}),
    ('AIC', 'survey 6.1', ['unit', 'H1', 'S', 'positive', 'varies'], dict(H1='(S) contains it', unit='as above')),
    ('cross-validation', 'survey 6.2', ['unit', 'H1', 'S', 'varies'], dict(H1='(S) contains it')),
    ('grids, close pairs, few bins nearly as good', 'survey 7.3 and 9.3, entry best-partition 7', ['unit', 'H1', 'positive', 'varies'], dict(unit='as above')),
    ('the limit for rough densities', 'survey 8.1, entry roughness 1', ['unit', 'variation'], {}),
    ('the limit for tame densities', 'entry roughness 4', ['unit', 'tame', 'smooth'], dict(tame='endless zigzags with p* below 2/3 were left out, as we have no theorem there')),
    ('the rate for tame densities', 'entry roughness 5', ['unit', 'tame', 'varies'], {}),
    ('the constant at steep poles', 'entry roughness 6', ['unit', 'tame', 'L2', 'quarter'], dict(tame='as above', L2='the loss is infinite')),
    ('equal bins at a pole', 'entry roughness 7', ['unit', 'tame', 'L2', 'pole'], dict(tame='as above', L2='the loss is infinite')),
    ('equal bins at jumps', 'entry roughness, section 2', ['unit', 'jump', 'corners'], {}),
    ('the crowd floor', 'entry roughness 11', ['unit', 'tame', 'steep', 'sides'], dict(tame='as above')),
    ('the limit on the half-line and the line', 'entry attainment, section 5', ['tail', 'L2', 'known'], dict(L2='the loss is infinite')),
    ('the number of bins is normal', 'entry best-partition 4, with flat pieces for the least number only. Survey 7.2 for named densities', ['tame', 'varies'], {}),
    ('the number of bins for a very heavy tail', 'entry best-partition 3', ['tail', 'tame', 'manybins'], dict(tail='the bounded case has B finite', tame='as above')),
]
EXEMPT = {'survey 4.3, 4.4, 9.2': 'about sequences: problem `trap`', 'survey 6.3': 'problem `few-cuts`, with its own near misses', 'survey 8.2, entry roughness 8 to 10': 'bounds without the best constant, for tame densities or for classes',
          'survey 8.3': 'pure powers: series `end` in `poles`', 'survey 8.4': 'about the worst density of a class', 'survey 9.1': 'about one density that depends on the rate r_n', 'survey 9.4': 'the uniform density', 'entry greedy 2 to 5': 'local, about one family, or about growing searches', 'entry regular 1 to 4': 'the conditions of 6.1 and 6.2'}

if __name__ == '__main__':
    with open(os.path.join(HERE, 'catalogue.json')) as f: cat = json.load(f)
    num_ = {r['id']: r for r in read('numbers.tsv')}; cur = {(r['id'], r['curve']): r for r in read('curves.tsv')}; mem = read('members.tsv'); bad, table, met = [], [], {i: 0 for i in cat}
    X = {i: facts(i, d, num_[i], Density(d['domain'], *d['parts'])) for i, d in cat.items() if not d['special']}; kind = lambda i: tuple(sorted({p[1] for p in cat[i]['parts']}))
    for name, where, cond, never in THEOREMS:
        inside = [i for i, x in X.items() if all(x[c] for c in cond)]; kinds = {kind(i) for i in inside}; miss = {c: [i for i, x in X.items() if not x[c] and all(x[b] for b in cond if b != c)] for c in cond}
        for i in inside: met[i] += 1
        if len(kinds) < 2: bad.append(f'{name}: {len(kinds)} kinds inside')
        bad += [f'{name}: no near miss for "{SAY[c]}"' for c in cond if not miss[c] and c not in never]
        table.append([name, where, str(len(inside)), str(len(kinds)), '; '.join(f'{SAY[c]}: ' + (f'{len(miss[c])}, such as {miss[c][0]}' if miss[c] else f'none ({never.get(c)})') for c in cond)]); print(' | '.join(table[-1]))
    lone = [i for i in X if not met[i] and float(num_[i]['J']) != 0]; bad += [f'{i}: no theorem covers it' for i in lone]
    got = {p: set() for p in composite.PAIRS}; at = f'{NS[4]:.0f}'
    for r in mem:
        if r['problem'] != 'composite': continue
        t = {k: num_[r['id']][k] for k in num_[r['id']]}; t.update(beta=num(t['beta']), jumps=int(t['jumps']), H1=t['H1'] == 'True', flat=num(t['flat']), tail=tuple(json.loads(t['tail'])) if t['tail'].startswith('[') else num(t['tail']) if t['tail'][:1].isdigit() else t['tail'])
        L = composite.levels(t, *(float(cur[r['id'], c][at]) for c in ('V', 'E', 's_n')), r['value'])
        for p in got:
            if all(L[f] == x for f, x in p): got[p].add(r['series'])
    bad += [f'pair {p} in {len(f)} families' for p, f in got.items() if len(f) < 2]; print(len(got), 'pairs of levels, the fewest families for one of them:', min(map(len, got.values())))
    with open(os.path.join(HERE, 'coverage.tsv'), 'w') as f: f.write('\n'.join('\t'.join(r) for r in [['theorem', 'where', 'densities', 'kinds', 'near misses'], *table, *([k, '', '', '', 'exempt: ' + v] for k, v in EXEMPT.items())]) + '\n')
    print('\n'.join(['MISSING:', *bad]) if bad else 'nothing is missing'); sys.exit(bool(bad))

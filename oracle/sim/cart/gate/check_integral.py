"""Reproduce the small-grid table and compare to independent calculations."""

import argparse
import csv
import subprocess
import sys


def generate(binary):
    commands = [(n, 12, 32) for n in (4, 8, 12, 16)]
    commands += [(8, 10, 28, gap) for gap in (.001, .005)]
    commands += [(n, 10, 28, 0, 'd2_p1346_i3213_3494', 65536) for n in (8, 16)]
    for i, cmd in enumerate(commands):
        output = subprocess.check_output([binary, 'wall_states.csv', *map(str, cmd)], text=True)
        sys.stdout.writelines(output.splitlines(keepends=True)[int(i != 0):])


def read(path):
    with open(path, newline='') as source:
        for row in csv.DictReader(source):
            yield {k: v if k == 'name' else float(v) for k, v in row.items()}


def check_draws(path, central, lengths):
    seen = set()
    discrepancies = []
    for row in read(path):
        key = row['name'], row['n']
        depth = row['depth']
        result = central[key]
        assert (key, depth) not in seen
        seen.add((key, depth))
        b = lengths[key[0]]**3/12
        fields = ('D', 'three') if depth == 1 else ('three', 'full', 'loss')
        for field in fields:
            estimate = result['one' if depth == 1 and field == 'three' else field]
            diff = abs(estimate-row[field])
            # A rare crossing may be absent in the sample. Allow ten maximal
            # observations in that case. This is a regression check only.
            floor = 10/row['draws'] if field == 'D' else 10*b/row['accepted']
            tolerance = max(5*row[field+'_se'], floor)
            assert diff <= tolerance, (key, depth, field, diff, tolerance)
            discrepancies.append(diff/tolerance)
    assert seen == {(key, depth) for key in central for depth in (1, 2)}
    print(f'{len(discrepancies)} comparisons, max fraction of tolerance {max(discrepancies):.4g}')


def check(path, draws):
    with open('wall_states.csv', newline='') as source:
        lengths = {r['name']: float(r['length']) for r in csv.DictReader(source)}
    rows = list(read(path))
    central = {(r['name'], r['n']): r for r in rows if not r['padding'] and r['probes'] == r['n']}
    assert set(central) == {(name, n) for name in lengths for n in (4, 8, 12, 16)}
    assert len(rows) == 26
    widths = {}
    dense = set()
    for r in rows:
        name, n, gap = r['name'], r['n'], r['padding']
        base = central[name, n]
        b = lengths[name]**3/12
        assert 0 < r['D'] <= r['loose'] <= 1
        assert 0 <= r['one'] <= r['three']+1e-12
        assert 0 <= r['loss'] and r['three'] <= r['full'] <= b+1e-10
        assert 0 <= r['one_lo'] <= r['one_hi'] <= b+1e-10
        assert 0 <= r['two_lo'] <= r['two_hi'] <= b+1e-10
        assert abs(r['three']+r['loss']-r['full']) < 1e-12
        assert 0 <= r['mass_error'] < 1e-9 and 0 <= r['child_error'] < 1e-9
        if gap:
            assert n == r['probes'] == 8 and r['D'] < base['D'] < r['loose']
            for prefix, score in [('one', 'one'), ('two', 'three')]:
                assert r[prefix+'_lo'] <= base[score] <= r[prefix+'_hi']
            widths[name, gap] = (r['two_hi']-r['two_lo'])*2*6**(1/3)/lengths[name]
        elif r['probes'] != n:
            assert name == 'd2_p1346_i3213_3494' and r['probes'] == 65536
            assert r['loss'] > base['loss']
            assert max(abs(r[k]-base[k]) for k in ('D', 'one', 'full')) < 1e-7
            dense.add(n)
    assert dense == {8, 16}
    assert set(widths) == {(name, gap) for name in lengths for gap in (.001, .005)}
    for gap in (.001, .005):
        print(f'padding {gap}, largest scaled width {max(widths[name, gap] for name in lengths):.7g}')
    for k in ('mass_error', 'child_error'):
        print(f'max {k} {max(r[k] for r in rows):.4g}')
    # enclose_four.py, exact decimal input, default padding
    ref = central['d2_p69_i1030_1356', 4]
    assert .214204361 <= ref['D'] <= .214376223
    assert .153575827 <= ref['one'] <= .153663316
    assert .169611979 <= ref['three'] <= .169664816
    if draws:
        check_draws(draws, central, lengths)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', metavar='BINARY', help='write CSV to stdout instead of checking')
    parser.add_argument('--table', default='integral.csv')
    parser.add_argument('--draws', help='rejection results from draw_walls.py')
    args = parser.parse_args()
    if args.generate:
        generate(args.generate)
    else:
        check(args.table, args.draws)

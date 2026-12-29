"""Compact the c5 integer solution by sharing normalized budget states."""
import sys
from fractions import Fraction as F
from math import lcm
from collections import defaultdict
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, '../cards/c5_allk_admissibility_asymptotics')
from probe_c5 import solve6

g, tree, rows, root = solve6()

# Relabel the c5 spine in split order, 3,1,2,4,5,6 in one-based notation.
nodes = {}


def emit(t):
    if len(t) == 2:
        i, y = t
        term = f'leaf {(1, 2, 0, 3, 4, 5)[i]} ({y.numerator}/{y.denominator})'
    else:
        p, left, right = t
        term = f'branch ({p.numerator}/{p.denominator}) t{emit(left)} t{emit(right)}'
    return nodes.setdefault(term, len(nodes))


top = emit(tree)
primal = ['import Simes.Primal', '', 'namespace Simes.K6', 'open Tree', '']
primal += [f'def t{i} : Tree 6 := {term}' for term, i in nodes.items()]
primal += [f'def tree := t{top}', 'end Simes.K6', '']
Path('Simes/SixTree.lean').write_text('\n'.join(primal))


sizes = []
for row in rows:
    sizes.append(1 + sum(sizes[ch] for _, _, ch in row))

# Reorder by profile and budget, normalize the outstanding target to 1.
states = defaultdict(dict)


def visit(levels, budgets, due, node):
    order = sorted(range(6), key=lambda i: (levels[i], budgets[i]))
    profile = tuple(levels[i] for i in order)
    unit = tuple(budgets[i]/due for i in order)
    if unit in states[profile]:
        return
    states[profile][unit] = sizes[node]
    for i, fraction, child in rows[node]:
        w = budgets[i]*(1-fraction)
        new, funds = levels.copy(), budgets.copy()
        new[i] -= 1
        funds[i] -= w
        visit(new, funds, due-w/new[i], child)


visit([7]*6, [F(1)]*6, g, root)
front = {}
for levels, candidates in states.items():
    keep = []
    for budgets in sorted(candidates):
        if not any(all(x <= y for x, y in zip(old, budgets)) for old in keep):
            keep.append(budgets)
    front[levels] = keep


def choices(levels, budgets, i):
    r = levels[i]-1
    new = list(levels)
    new[i] -= 1
    profile = tuple(sorted(new))
    left = [p for p in range(6) if p != i]
    for funds in front[profile]:
        for j, v in enumerate(profile):
            if v != r or funds[j] > budgets[i]:
                continue
            ratio = (r-budgets[i])/(r-funds[j])
            right = [p for p in range(6) if p != j]
            if all(budgets[a] >= ratio*funds[b] for a, b in zip(left, right)):
                right.insert(i, j)
                yield (profile, funds), ratio, tuple(right)


seen = {}
perms = {}
lines = []


def six(entries):
    return 'six ' + ' '.join(map(str, entries))


def use(state):
    if state in seen:
        return seen[state]
    levels, budgets = state
    links = []
    for i in range(6):
        if budgets[i] >= levels[i]-1:
            links.append('none')
            continue
        child, ratio, perm = min(choices(levels, budgets, i), key=lambda z:
            (z[0] not in seen, states[z[0][0]][z[0][1]]))
        target = use(child)
        pi = perms.setdefault(perm, len(perms))
        u = ratio.numerator
        links.append(f'(some ⟨{u},{ratio.denominator-u},p{pi},r{target}⟩)')
    den = lcm(*(q.denominator for q in budgets))
    vec = six([int(q*den) for q in budgets])
    index = len(seen)
    seen[state] = index
    lines.append(f'def r{index} : Cert 6 := certify\n'
                 f'  ⟨{six(levels)}, {vec}, {den}⟩\n  ({six(links)}) (by decide +kernel)')
    return index


root = use(((7,)*6, (1/g,)*6))
header = ['import Simes.Compression', '', 'namespace Simes.K6', 'open Compression', '']
for perm, idx in perms.items():
    header.append(f'def p{idx} : Rename 6 := ⟨{six(perm)}, by decide +kernel⟩')
Path('Simes/SixData.lean').write_text('\n'.join(header + lines +
    [f'def certificate := r{root}', 'end Simes.K6', '']))

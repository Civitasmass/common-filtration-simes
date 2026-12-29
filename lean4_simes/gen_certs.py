"""Translate the four c3 JSON DAGs into closed Lean terms."""
import json
from pathlib import Path

cards = Path('../cards/c3_simes_exact_admissibility')


def generate(k):
    data = json.loads((cards / f'kappa{k}_cert.json').read_text())
    lines = ['import Simes.Dual', '', f'namespace Simes.K{k}', '', 'open Tree Rule', '']
    for j, node in enumerate(data['primal']):
        if len(node) == 3:
            i, n, d = node
            term = f'leaf {i} ({n}/{d})'
        else:
            n, d, a, b = node
            term = f'branch ({n}/{d}) t{a} t{b}'
        lines.append(f'def t{j} : Tree {k} := {term}')
    lines.extend(['', f"def tree := t{data['primal_root']}", ''])
    for j, row in enumerate(data['dual']):
        ws, ns = 'none', 'paid'
        for i, n, d, child in reversed(row):
            ws = f'if i.val = {i} then some ({n}/{d}) else {ws}'
            ns = f'if i.val = {i} then r{child} else {ns}'
        var = 'i' if row else '_'
        lines.extend([f'def r{j} : Rule {k} := row', f'  (fun {var} => {ws})',
                      f'  (fun {var} => {ns})'])
    den, num = data['kappa']
    lines.extend(['', f"def rule := r{data['dual_root']}", f'def g : Q := {num}/{den}',
                  '', f'end Simes.K{k}', ''])
    Path(f'Simes/Data{k}.lean').write_text('\n'.join(lines))


if __name__ == '__main__':
    for k in range(2, 6):
        generate(k)

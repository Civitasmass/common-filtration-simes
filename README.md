# E-processes in a common filtration: Simes corrections, mergers and Gaussian evidence

Sources, verification programs and Lean 4 proofs for three papers by Jing Qian.

| Directory | Paper |
|---|---|
| `paper1_simes_asymptotics` | The sharp second-order correction for Simes tests in a common filtration (hexagon:2612.11118) |
| `paper2_causal_mergers` | Complete classes for causal e-process and test supermartingale mergers |
| `paper3_gaussian_simes` | Benjamini–Hochberg and Simes tests for correlated Gaussian evidence and common-filtration copulas |
| `cards` | Scripts and exact certificate tables called by the program of Paper 1 and by the Lean generators |
| `lean4_simes` | Lean 4.37.1 library, `Std` only |

## Run the checks

Tested with Python 3.14. Papers 1 and 2 use the standard library only.
Paper 3 needs the packages in `requirements.txt`. Keep assertions enabled
(do not pass `-O`).

```sh
(cd paper1_simes_asymptotics && python3 verify_paper1.py)
(cd paper2_causal_mergers && python3 verify_paper2.py)
(cd paper3_gaussian_simes && python3 verify_paper3.py)
(cd lean4_simes && lake build)
```

Each program rewrites its `.log` file. The logs supplied here come from
the same programs.

## What is and is not formalized

The Lean library covers finite statements: the sharp corrections for two
to six processes, strict enlargement and the finite admissibility
criterion in those dimensions, the increasing-report example with price
6/5 and the five-piece SupFDR formula for two true and one false null.
The asymptotic theorem, the correction for seven processes, the
complete-class theorems, the Gaussian results and the copula
classification are proved in the papers and are not formalized. The
programs check constants, certificates and examples in these parts.

Released under the MIT License.

# E-processes in a common filtration: Simes corrections, mergers and Gaussian evidence

Sources, verification programs and Lean 4 proofs for three papers by Jing Qian.

| Directory | Paper | Hexagon | Zenodo |
|---|---|---|---|
| `paper1_simes_asymptotics` | The sharp second-order correction for Simes tests in a common filtration | [2612.11118](https://hexagonmath.org/2612.11118) | [10.5281/zenodo.25750466](https://doi.org/10.5281/zenodo.25750466) |
| `paper2_causal_mergers` | Complete classes for causal e-process and test supermartingale mergers | [2612.11120](https://hexagonmath.org/2612.11120) | [10.5281/zenodo.25750546](https://doi.org/10.5281/zenodo.25750546) |
| `paper3_gaussian_simes` | Benjamini–Hochberg and Simes tests for correlated Gaussian evidence and common-filtration copulas | [2612.11121](https://hexagonmath.org/2612.11121) | [10.5281/zenodo.25750723](https://doi.org/10.5281/zenodo.25750723) |

`cards` holds the scripts and exact certificate tables called by the program of Paper 1 and by the Lean
generators. `lean4_simes` is the Lean 4.37.1 library, using `Std` only.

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

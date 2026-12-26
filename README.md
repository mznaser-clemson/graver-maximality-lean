# Graver's maximality conjecture in dimension three: Lean 4 proof

This repository supports the paper

> M.Z. Naser, *An Alternative Discharging Proof of Graver's Maximality Conjecture in Dimension Three*, 2026.

The theorem states that, for any finite graph, the generic 3-dimensional rigidity matroid and the generic quadratic cofactor matroid have the same rank. Consequently, the rigidity matroid is the greatest abstract 3-rigidity matroid. The conjecture was first proved by B. Jackson and S. Tanigawa ([arXiv:2612.32313](https://arxiv.org/abs/2612.32313)). This is an alternative proof, developed with AI agents.

## Contents

| Item | Contents |
|---|---|
| [`paper.pdf`](paper.pdf) | The paper (arXiv submission version). |
| [`lean/`](lean) | Lean 4 sources (315 modules), build script, and build and audit logs. Start with [`lean/README.md`](lean/README.md). |
| [`appendix-evidence/`](appendix-evidence) | Working notes, manuscript sources D1 to D8, activity register, and the script that reproduces Tables A.1 and A.2. |

## Main statement

`Graver.theorem_2_1` in [`lean/Graver/Real.lean`](lean/Graver/Real.lean) is Theorem 2.1 of the paper. It depends only on the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

## How to check it

The proof uses Lean 4.19.0 and mathlib at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Set `GRAVER_LEAN` to the Lean executable and `GRAVER_MATHLIB` to a built mathlib checkout, then run

```text
cd lean
python -B verify.py
```

For the source comparison of Appendix A (Python 3.8 or later, no packages), run

```text
cd appendix-evidence
python -B verify.py
```

## License

Except for `paper.pdf` and the manuscript sources `D1.tex` to `D8.tex` in `appendix-evidence/`, the files are released under the Apache License 2.0. See [`LICENSE`](LICENSE). The Apache license does not cover the paper or these manuscript sources, whose copyright remains with the author.

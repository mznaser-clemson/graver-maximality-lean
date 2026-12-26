# Graver’s maximality theorem in dimension three

The Lean project proves the two claims in Theorem 2.1 for every finite order. [Real.lean](Graver/Real.lean) states the result for separately generic real placements in three and two dimensions. [Maximality.lean](Graver/Maximality.lean) gives the symbolic statement. No mathematical conjecture or external paper is a hypothesis of either result.

## What to check first

| Declaration | Claim |
|---|---|
| [`Graver.theorem_2_1`](Graver/Real.lean) | Given algebraically independent spatial coordinates and separately algebraically independent planar coordinates, the row ranks agree on every edge family. The spatial rank satisfies both abstract rigidity axioms and dominates every competitor. |
| [`Graver.graver`](Graver/Maximality.lean) | The same two conclusions for symbolic generic matrices, with no placement input. |
| [`Graver.ranks`](Graver/Equality.lean) | For every natural number n and every family of pairs, spatial rank equals cofactor rank. |
| [`Graver.maximality`](Graver/Maximality.lean) | Spatial rigidity is itself an abstract 3-rigidity matroid and every such rank is at most the spatial rank on every edge family. |
| [`Graver.deletion_bound`](Graver/Consequences.lean) | Proposition 6.1 with the cofactor flat law discharged. The proof applies the local deletion argument directly. |
| [`Graver.spatial_formula`](Graver/Consequences.lean) | The ordered body formula on spatial flats, including at the ambient order. |

An arbitrary finite vertex set is numbered by `Fin n`. An edge is a pair of labels in strictly increasing order. A family is an arbitrary predicate on those pairs. [Target.lean](Graver/Target.lean) defines both ranks by the dimension of the corresponding row span. The symbolic field is the fraction field of the polynomial ring in three coordinates per label over the rationals. The cofactor rows use only the first two. [Planar/Real.lean](Graver/Planar/Real.lean) verifies the two-coordinate version without assuming any joint genericity with the spatial placement.

[Spokes.Rank](Graver/Spokes/Five.lean) uses the rank-function axioms of a finite matroid. Closure of a family consists of the edges whose addition leaves rank unchanged. [Abstract/Axioms.lean](Graver/Abstract/Axioms.lean) gives the two closure axioms. The comparison quantifies over every such rank function. Competitors need no linear representation.

## How the proof is assembled

| Part | Main source files |
|---|---|
| Cofactor replacement | [Five-neighbor star](Graver/CofactorFan/CfStar.lean), [polynomial rate line](Graver/BadLine/Line.lean), [local rank reduction](Graver/Boundary/Cap.lean), [double-V](Graver/TraceBuild/Solve.lean) |
| Cofactor flat law | [Low rank drop and ordered cover](Graver/FlatProof/DropBound.lean), [weak order](Graver/Comparison/Cover.lean), [extension rules](Graver/Comparison/FromFlat.lean) |
| §2 | [First witness](Graver/Witness.lean), [five spokes](Graver/Spokes/Five.lean), [ranks](Graver/Low.lean), [motions](Graver/Motions.lean) |
| §3 | [Five-neighbor classification](Graver/Bridge/GraphClassification.lean), [affine alternative](Graver/Bridge/AllMotions.lean), [isolation](Graver/Frame/Isolated.lean), [twins](Graver/Twin/Gain.lean) |
| §4 | [One pivot](Graver/Mover/Finish.lean), [two-pivot base](Graver/PairBase/Finish.lean), [anchor induction](Graver/Anchor/Induct.lean), [pinned contradiction](Graver/Several/NoPins.lean) |
| §§5–6 | [Incident count](Graver/Bridge/Incident.lean), [common factor](Graver/Divisor/Geometry.lean), [coprime case](Graver/Coprime/Transport.lean), [deletion estimate](Graver/Bridge/SixOne.lean) |
| §7 | [Shared neighbors](Graver/Sharing/Exclusive.lean), [mixed configurations](Graver/Mixed/Cap.lean) |
| §8 | [Geometric data](Graver/SixBridge/Finish.lean), [rank two](Graver/Recipients/RankTwo.lean), [rank three](Graver/Recipients/RankThree.lean), [rank four](Graver/Recipients/RankFour.lean) |
| §9 | [Payments](Graver/Distribution/Local.lean), [degree sum](Graver/Charge.lean), [assembly](Graver/Anchor/Finish.lean) |
| Maximality | [Spatial axioms](Graver/Abstract/Spatial.lean), [all abstract clique ranks](Graver/Abstract/Clique.lean), [ordered-cover bound](Graver/Abstract/Greatest.lean) |

The main theorems discharge the hypotheses of earlier reductions. Some historical comments describe the work remaining at the time an individual lemma was written. The proof uses alternate arguments in several sections. The formal statements do not certify every sentence of the manuscript, editorial choices, citations or publication priority.

## Reproduce

Use Lean 4.19.0 and mathlib at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From this folder run

```text
python -B verify.py
```

[verify.py](verify.py) uses the toolchain and prebuilt mathlib at `%LOCALAPPDATA%\GraverLean` on the development computer. Elsewhere set `GRAVER_LEAN` to the Lean executable and `GRAVER_MATHLIB` to the mathlib checkout with its dependencies built in the normal Lake directories. The script does not download anything. Set `GRAVER_JOBS` to reduce the default of four parallel compiler processes if necessary. The [Lake metadata](lakefile.toml) and [toolchain](lean-toolchain) are included. The direct compiler script is the tested route.

The verifier builds every project module in a fresh directory in dependency order. It checks the compiler and mathlib versions, import coverage and source hashes. [Audit.lean](Audit.lean) checks the dependencies of all theorem declarations in the Graver namespace against the three standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. It prints the theorem types and selected definitions so a reader can inspect the mathematical transcription.

For an additional kernel check run `python -B verify.py --replay`. [Replay.lean](Replay.lean) starts from an environment containing only the dependency modules. It replays project declarations module by module, then checks that both main theorem names have been added. Lean's replay skips unsafe and partial declarations. The project audit checks the actual theorem dependencies separately. This is a second pass through the same Lean kernel.

## Scope of the evidence

The theorem for real coordinates has only the two genericity assumptions from the paper. The symbolic theorem has none. The proofs of the cofactor facts are included. The audit admits no project-specific axiom. No network service, graph search, native decision procedure or external proof oracle is required for the checks.

The proof and review by the project contributors are internal. Expert readers should check that the rank definitions, the closure axioms and the published statements are the ones they intend. See the two coordinate matrices in [One.lean](Graver/One.lean) and [Planar/Real.lean](Graver/Planar/Real.lean), the [input definitions](Graver/Target.lean) and the [two closure axioms](Graver/Abstract/Axioms.lean). The file `SHA256SUMS.txt` records the source digests for this edition.


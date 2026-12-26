import Graver.Distribution.Lines
import Graver.BadLine.Line

/-! Theorem 2.1, rank equality for every edge set at every finite order. -/
namespace Graver

theorem cofactor_doubleV : Comparison.DoubleV :=
  TraceBuild.solve (fun s => BadLine.exists_line s)

theorem cofactor_formula (n : ℕ) : Comparison.FlatFormula n :=
  FlatProof.formula_of_doubleV cofactor_doubleV n

theorem rank_equality : RankEquality :=
  Distribution.from_six cofactor_formula (Recipients.six_of_formula cofactor_formula)

theorem ranks (n : ℕ) (E : Spokes.Family (Edge n)) : spatial n E = cofactor n E :=
  rank_equality n E
end Graver

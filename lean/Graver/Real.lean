import Graver.Consequences
import Graver.Planar.Real

/-! The real-coordinate statement. The spatial and planar placements
are generic separately. There is no joint genericity condition. -/
namespace Graver
open Abstract Spokes

theorem rank_ext {n : ℕ} {r s : Spokes.Rank (Graver.Edge n)}
    (eq : ∀ E, r E = s E) : r = s := by
  cases r with
  | mk f _ _ _ _ =>
    cases s with
    | mk g _ _ _ _ =>
      have same : f = g := funext eq
      subst g
      rfl

theorem real_maximality {n : ℕ} {x : Slot n → ℝ}
    (hx : AlgebraicIndependent ℚ x) :
    Axioms (rowRank ℝ (One.testRow false x)) ∧
    ∀ r : Spokes.Rank (Graver.Edge n), Axioms r →
      ∀ E : Family (Graver.Edge n), r E ≤ rowRank ℝ (One.testRow false x) E := by
  have id : rowRank ℝ (One.testRow false x) = spatial n :=
    rank_ext (Placement.spatial_rank hx)
  rw [id]
  exact maximality n

theorem theorem_2_1 {n : ℕ} {x : Slot n → ℝ} {p : Fin n × Fin 2 → ℝ}
    (hx : AlgebraicIndependent ℚ x) (hp : AlgebraicIndependent ℚ p) :
    (∀ E : Family (Graver.Edge n),
      rowRank ℝ (One.testRow false x) E = rowRank ℝ (Planar.row p) E) ∧
    Axioms (rowRank ℝ (One.testRow false x)) ∧
    ∀ r : Spokes.Rank (Graver.Edge n), Axioms r →
      ∀ E : Family (Graver.Edge n), r E ≤ rowRank ℝ (One.testRow false x) E :=
  ⟨Planar.ranks hx hp,real_maximality hx⟩

end Graver

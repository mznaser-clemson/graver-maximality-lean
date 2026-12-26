import Graver.Equality
import Graver.Abstract.Greatest
import Graver.Abstract.Spatial

/-! Graver's maximality assertion for abstract 3-rigidity matroids.
The ground set consists of the unordered pairs of distinct vertices
of Fin n, written in increasing order. -/
namespace Graver
open Spokes Abstract

theorem maximality (n : ℕ) :
    Axioms (spatial n) ∧
    ∀ r : Spokes.Rank (Graver.Edge n), Axioms r →
      ∀ E : Family (Graver.Edge n), r E ≤ spatial n E := by
  refine ⟨spatial_axioms n,?_⟩
  intro r h E
  rw [ranks]
  exact upper (cofactor_formula n) h E

/-- The two conclusions of the main theorem. -/
theorem graver :
    RankEquality ∧ ∀ n, Axioms (spatial n) ∧
      ∀ r : Spokes.Rank (Graver.Edge n), Axioms r →
        ∀ E : Family (Graver.Edge n), r E ≤ spatial n E :=
  ⟨rank_equality,maximality⟩

end Graver

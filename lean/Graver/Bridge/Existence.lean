import Graver.Bridge.Real
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.Data.Real.Cardinality

namespace Graver.Placement
open Cardinal

theorem exists_real (n : ℕ) : ∃ p : Slot n → ℝ, AlgebraicIndependent ℚ p := by
  classical
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis ℚ ℝ
  haveI : Infinite s := by
    by_contra fin
    haveI : Finite s := not_infinite_iff_finite.mp fin
    have count : #ℚ ≤ ℵ₀ := Cardinal.mk_le_aleph0
    have bad : #ℝ ≤ ℵ₀ := by
      cases isEmpty_or_nonempty s with
      | inl he =>
        haveI : Algebra.IsAlgebraic ℚ ℝ := h.isEmpty_iff_isAlgebraic.mp he
        exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ).trans (sup_le count le_rfl)
      | inr hn =>
        have small : #s ≤ ℵ₀ := Cardinal.mk_le_aleph0
        have r := h.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id] at r
        exact r.le.trans (sup_le (sup_le count small) le_rfl)
    exact not_le_of_gt Cardinal.aleph0_lt_continuum (Cardinal.mk_real ▸ bad)
  let e := Infinite.natEmbedding s
  let f : Slot n ↪ s := (Fintype.equivFin _).toEmbedding.trans
    (Fin.valEmbedding.trans e)
  exact ⟨_,h.1.comp f f.injective⟩
end Graver.Placement

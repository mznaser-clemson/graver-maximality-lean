import Graver.Boundary.Count
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000

theorem outside_low (free : cofactor n G = size G) (six : T.card = 6)
    (core : 9 ≤ size (induced G T)) (more : ¬ active G ⊆ T)
    (gap : cofactor n G < cofactor n (join G (onSet T))) :
    ∃ u ∈ active G, u ∉ T ∧ valence G u ≤ 5 := by
  let X := active G \ T
  have pos : 0 < X.card := card_pos.mpr (sdiff_nonempty.mpr more)
  have cov : active G ⊆ T ∪ X := by
    intro i hi
    by_cases it : i ∈ T
    · exact mem_union.mpr (.inl it)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hi,it⟩))
  have inc : incl (join G (onSet T)) (onSet (T ∪ X)) := by
    rintro e (m|m)
    · exact ⟨cov (endpoints _ m).1,cov (endpoints _ m).2⟩
    exact ⟨mem_union_left _ m.1,mem_union_left _ m.2⟩
  have bound := (cofactor n).mono inc
  have card : (T ∪ X).card = T.card + X.card :=
    card_union_of_disjoint (disjoint_left.mpr (fun _ m g => (mem_sdiff.mp g).2 m))
  rw [Complete.formula (cofactor_rules n),card,six,if_neg (by omega)] at bound
  have sub : incl (induced G T) (induced G Xᶜ) :=
    fun _ m => ⟨m.1,mem_compl.mpr (fun q => (mem_sdiff.mp q).2 m.2.1),mem_compl.mpr (fun q => (mem_sdiff.mp q).2 m.2.2)⟩
  have one := size_mono sub
  have two := count G X
  have three := inside_bound free X
  by_contra! no
  have low : 6 * X.card ≤ ∑ i ∈ X, valence G i := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun i m => no i (mem_sdiff.mp m).1 (mem_sdiff.mp m).2)
  split at three <;> omega
end Graver.Boundary

import Graver.Bridge.Actual

noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset Filter Topology Submodule
open Graver.Placement Divisor

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1100000

variable {n : ℕ} {U X : Finset (Fin n)} {F B : Family (Edge n)}
  {v x : Fin n} {p : Slot n → ℝ}


theorem flex (gen : AlgebraicIndependent ℚ p) (h : FirstFailure n) (basis : Witness B)
    (low : valence B x = 5) :
    ∃ w : Slot n → ℝ,
      (∀ e : Edge n, B e → Stress.rate (columnAt p) (field p w) e.val.1 e.val.2 = 0) ∧
      (∀ e : Edge n, Stress.rate (columnAt p) (field p w) e.val.1 e.val.2 = 0 →
        (spatial n).spans B e) := by
  let T := allEdges (Edge n)
  have sub : incl B T := fun _ _ => trivial
  have line : finrank (FieldAt n) (Motions B T) = 1 := motion_line h basis low
  have non : ¬ vel p B ≤ vel p T := by
    intro le
    have d := Submodule.finrank_mono le
    have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (dist p B)
    have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (dist p T)
    change rowRank ℝ (One.testRow false p) B + finrank ℝ (vel p B) = _ at a
    change rowRank ℝ (One.testRow false p) T + finrank ℝ (vel p T) = _ at b
    rw [spatial_rank gen] at a b
    have := dimension sub
    omega
  have ex : ∃ u ∈ vel p B, u ∉ vel p T := by
    by_contra! hz
    exact non (fun {_} => hz _)
  obtain ⟨u,hu,nu⟩ := ex
  obtain ⟨w,rfl⟩ := (pairing n).surjective u
  refine ⟨w,?_,?_⟩
  · intro f hf
    rw [evaluation,neg_eq_zero]
    exact (mem_dualAnnihilator _).mp hu _ (subset_span ⟨f,hf,rfl⟩)
  intro f hf
  rw [evaluation,neg_eq_zero] at hf
  by_contra miss
  have eq : dist p (add B f) = dist p T := by
    apply Submodule.eq_of_le_of_finrank_eq (rows_mono _ (fun _ _ => trivial))
    exact (spatial_rank gen _).trans ((full_if_missed sub line (e:=f) trivial miss).trans
      (spatial_rank gen T).symm)
  apply nu
  change pairing n w ∈ (dist p T).dualAnnihilator
  rw [← eq]
  have bound : dist p (add B f) ≤ LinearMap.ker (pairing n w) := by
    apply span_le.mpr
    rintro _ ⟨e,(he|rfl),rfl⟩
    · exact (mem_dualAnnihilator _).mp hu _ (subset_span ⟨e,he,rfl⟩)
    · exact hf
  exact (mem_dualAnnihilator _).mpr (fun _ he => bound he)

namespace Anchors
variable (D : Anchors p v)

def ids (i : Option (Fin 4)) := Option.elim i v D.a

theorem ids_inj : Function.Injective D.ids := by
  rintro (_|i) (_|j) eq
  · rfl
  · exact (D.off j eq.symm).elim
  · exact (D.off i eq).elim
  · exact congrArg some (D.distinctLabels eq)

theorem cols_ids (i : Option (Fin 4)) :
    columnAt p (D.ids i) = D.five (columnAt p v) i := by cases i <;> rfl


theorem no_triangle (a : ¬ HasPivot B x) (nbr : ∀ i, D.ids i ∈ neighbors B x)
    {w : Slot n → ℝ}
    (det : ∀ e : Edge n, Stress.rate (columnAt p) (field p w) e.val.1 e.val.2 = 0 →
        (spatial n).spans B e) :
    NoTriangle (Matrix.of (fun i j => Stress.rate (columnAt p) (field p w) (D.ids i) (D.ids j))) := by
  intro i j k ij ik jk hij hik hjk
  apply a
  have eij := D.ids_inj.ne ij
  have eik := D.ids_inj.ne ik
  have ejk := D.ids_inj.ne jk
  refine ⟨{D.ids i,D.ids j,D.ids k},card_eq_three.mpr ⟨_,_,_,eij,eik,ejk,rfl⟩,?_,?_⟩
  · exact insert_subset (nbr _) (insert_subset (nbr _) (singleton_subset_iff.mpr (nbr _)))
  intro f hf
  apply det
  have ne := f.property.ne
  simp only [Matrix.of_apply] at hij hik hjk
  simp only [onSet,mem_insert,mem_singleton] at hf
  rcases hf with ⟨hi|hi|hi,hj|hj|hj⟩ <;> rw [hi,hj] <;>
    first | exact hij | exact hik | exact hjk |
      exact (ne (hi.trans hj.symm)).elim |
      rw [Stress.rate_swap]; assumption

end Anchors
end Graver.Deletion

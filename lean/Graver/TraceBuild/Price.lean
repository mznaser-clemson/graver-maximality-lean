import Graver.TraceBuild.Rows
/-! # The prescribed line has codimension one among admissible rates -/
noncomputable section
namespace Graver.TraceBuild
open Spokes Complete Finset Module Submodule Comparison FlatProof Boundary
open scoped Classical
set_option maxHeartbeats 500000
variable {n : ℕ} {S T U : Finset (Fin n)} {v c u : Fin n}
    {G F : Family (Edge n)} {e : Edge n}


def fixedPart (T U : Finset (Fin n)) : Family (Edge n) := fun e => onSet T e ∧ ¬ onSet U e

theorem member (h : G e) : Zero.row true e ∈ forms G :=
  subset_span ⟨e,h,rfl⟩

namespace Line
variable (L : Line T U)

theorem increasing (h : incl F G) : L.system F ≤ L.system G :=
  sup_le_sup_left (rows_mono _ h) _

theorem vec (G : Family (Edge n)) (e : Edge n) : L.vector e ∈ L.system G :=
  Submodule.mem_sup_left (subset_span ⟨e,rfl⟩)

theorem recover (G : Family (Edge n)) :
    forms (join G (onSet T)) = L.system G ⊔ span (FieldAt n) {Zero.row true L.pivot} := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    rcases he with h|h
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (member h))
    apply (Submodule.smul_mem_iff _ ((L.nonzero _).mpr L.nz)).mp
    have a := L.vec G e
    rw [L.vector_eq h] at a
    rw [← sub_add_cancel (L.pval L.pivot • Zero.row true e) (L.pval e • Zero.row true L.pivot)]
    exact Submodule.add_mem _ (Submodule.mem_sup_left a)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (subset_span (Set.mem_singleton _))))
  have m : Zero.row true L.pivot ∈ forms (join G (onSet T)) := member (.inr L.pivot_mem)
  refine sup_le (sup_le (span_le.mpr ?_) (rows_mono _ (fun _ h => .inl h)))
    (span_le.mpr (Set.singleton_subset_iff.mpr m))
  rintro _ ⟨e,rfl⟩
  by_cases h : onSet T e
  · rw [L.vector_eq h]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (member (.inr h))) (Submodule.smul_mem _ _ m)
  rw [L.vector_zero h]
  exact Submodule.zero_mem _

theorem tariff (G : Family (Edge n)) : price T G ≤ L.cost G + 1 := by
  have one : finrank (FieldAt n) (span (FieldAt n) {Zero.row true L.pivot}) ≤ 1 := by
    simpa using (finrank_span_le_card (R := FieldAt n) ({Zero.row true L.pivot} : Set _))
  have := Submodule.finrank_sup_add_finrank_inf_eq (L.system G) (span (FieldAt n) {Zero.row true L.pivot})
  change finrank (FieldAt n) ↥(forms (join G (onSet T))) ≤ finrank (FieldAt n) ↥(L.system G) + 1
  rw [L.recover G]
  omega

theorem exact_cost (G : Family (Edge n)) : L.present G ↔ price T G = L.cost G + 1 := by
  have sub : L.system G ≤ forms (join G (onSet T)) := by rw [L.recover G]; exact le_sup_left
  have eq : Zero.row true L.pivot ∈ L.system G ↔ price T G = L.cost G := by
    have eq' : Zero.row true L.pivot ∈ L.system G ↔ forms (join G (onSet T)) = L.system G := by
      rw [L.recover G,sup_eq_left,span_le,Set.singleton_subset_iff]
      rfl
    rw [eq']
    exact ⟨fun h => congrArg (fun V : Submodule (FieldAt n) (Slot n → FieldAt n) => finrank (FieldAt n) ↥V) h,
      fun h => (Submodule.eq_of_le_of_finrank_eq sub h.symm).symm⟩
  have lo : L.cost G ≤ price T G := Submodule.finrank_mono sub
  have hi := L.tariff G
  unfold present
  rw [eq]
  omega

theorem limit (count : size (fixedPart T U) = 9) (G : Family (Edge n)) (h : L.present G) :
    size (induced G T) ≤ 9 := by
  rw [← count]
  apply size_mono
  intro e he
  refine ⟨he.2,fun hu => h ?_⟩
  apply (Submodule.smul_mem_iff _ ((L.nonzero _).mpr hu)).mp
  have a := L.vec G e
  rw [L.vector_eq he.2] at a
  rw [← sub_sub_cancel (L.pval L.pivot • Zero.row true e) (L.pval e • Zero.row true L.pivot)]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_right (member he.1))) a

def trace (six : T.card = 6) (count : size (fixedPart T U) = 9) : Trace T where
  six := six
  test := L.cost
  present := L.present
  restrict := fun sub ok mem => ok (L.increasing sub mem)
  limit := L.limit count
  tariff := L.tariff
  exactCost := L.exact_cost
  matrix := fun u out => ⟨L.augment u out,rfl⟩

end Line
end Graver.TraceBuild

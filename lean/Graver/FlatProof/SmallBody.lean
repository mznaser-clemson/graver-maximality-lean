import Graver.FlatProof.Outside

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

/-- A local replacement for the cyclic-flat input. The drop is measured
in the cofactor rank. The four-clique is in the neighborhood itself. -/
def SmallBody (n : ℕ) : Prop :=
  ∀ F : Family (Graver.Edge n), Closed F → (∃ e, F e) → Cyclic F →
    ∃ v, cofactor n F ≤ cofactor n (without F v) + 4 ∧
      ∃ S ⊆ neighbors F v, 4 ≤ S.card ∧ incl (onSet S) F

theorem completion (flat : Closed F) (sub : b ⊆ neighbors F v) (big : 4 ≤ b.card)
    {A : Family (Graver.Edge n)} (old : incl (without F v) A)
    (cost : cofactor n A ≤ cofactor n (without F v) + 1)
    (full : incl (onSet b) A) : incl (onSet b) F := by
  intro f hf
  by_contra miss
  have lo := lower_four flat sub big hf miss
  let D := join A (onSet (insert v b))
  have off : v ∉ b := fun g => off_neighbors (sub g)
  have hi : cofactor n D ≤ cofactor n A + 3 := clique_cost A off full
  have inc : incl (add (keep F v b) f) D := by
    rintro g (m|rfl)
    · exact (star_inside b g m).imp (old g) id
    exact .inl (full _ hf)
  have le := (cofactor n).mono inc
  have sp : (cofactor n).spans (keep F v b) f :=
    le_antisymm (by omega) ((cofactor n).self_le _ _)
  exact miss (flat _ ((cofactor n).spans_mono (fun _ m => m.1) sp))

theorem simplicial_of_small (flat : Closed F) (cyc : Cyclic F)
    (small : cofactor n F ≤ cofactor n (without F v) + 4)
    (body : ∃ S ⊆ neighbors F v, 4 ≤ S.card ∧ incl (onSet S) F) :
    Simplicial F v := by
  obtain ⟨C,hC,large,covered⟩ := body
  let T := (neighbors F v).powerset.filter (fun b => incl (onSet b) F)
  have cm : C ∈ T := mem_filter.mpr ⟨mem_powerset.mpr hC,covered⟩
  obtain ⟨S,hs,maximal⟩ := exists_max_image T card ⟨C,cm⟩
  obtain ⟨m,clq⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp m
  have big := large.trans (maximal C cm)
  refine ⟨by rw [← card_neighbors];exact big.trans (card_le_card sub),?_⟩
  have gap (z) (vz : z ∈ neighbors F v) (out : z ∉ S) :
      ∃ e, onSet (insert z S) e ∧ ¬ F e := by
    by_contra! all
    have count := maximal (insert z S) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset vz sub),all⟩)
    rw [card_insert_of_not_mem out] at count
    omega
  have rev : neighbors F v ⊆ S := by
    intro z vz
    by_contra outside
    obtain ⟨w,vw,outer,wz⟩ := no_lone flat cyc sub big clq outside vz (gap _ vz outside)
    obtain ⟨e,em,miss⟩ := gap w vw outer
    have full := cross_fill flat small sub big clq outside vz vw outer wz em miss
    have old : incl (without F v) (cl (add (without F v) e)) := fun _ m => incl_cl _ _ (.inl m)
    have cost := (cofactor n).unit (without F v) e
    rw [← cl_eq (add (without F v) e)] at cost
    have done := completion flat (insert_subset vz sub) (by rw [card_insert_of_not_mem outside];omega)
      old cost full
    obtain ⟨f,hf,no⟩ := gap z vz outside
    exact no (done _ hf)
  exact fun _ m => clq _ (on_mono rev _ m)

theorem SmallBody.core (law : SmallBody n) : CoreLaw n := by
  intro F flat ne cyc
  obtain ⟨v,small,body⟩ := law F flat ne cyc
  exact ⟨v,simplicial_of_small flat cyc small body⟩

theorem SmallBody.formula (law : SmallBody n) : FlatFormula n := law.core.formula

end Graver.FlatProof

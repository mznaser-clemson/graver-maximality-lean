import Graver.CofactorFan.Extra

noncomputable section
namespace Graver.CofactorFan.Extra
open Spokes Complete Finset Comparison Midpoint Zero One Submodule
open scoped Classical
set_option maxHeartbeats 700000
variable {n : ℕ} {v : Fin n} {G : Family (Graver.Edge n)} {e f g : Graver.Edge n}
variable (A : Extra v)

@[simp] theorem empty_system (G : Family (Graver.Edge n)) :
    (empty v).system G = rows (FieldAt n) (row true) G := by
  have eq : (empty v).space = ⊥ := by
    apply le_bot_iff.mp
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp [vec,empty,funext_iff]
  rw [system,eq,bot_sup_eq]

theorem empty_rank (G : Family (Graver.Edge n)) :
    (empty v).rank G = cofactor n G := by
  rw [rank,empty_system]
  rfl

theorem empty_spans (G : Family (Graver.Edge n)) (e : Graver.Edge n) :
    (empty v).spans G e ↔ (cofactor n).spans G e := by
  rw [spans,empty_system]
  exact (Isolated.spans_iff _ _ _).symm

theorem add_sys (G : Family (Graver.Edge n)) (e : Graver.Edge n) :
    A.system (add G e) = A.system G ⊔ span (FieldAt n) {row true e} := by
  unfold system rows
  rw [show {x | add G e x} = {x | G x} ∪ {e} by rfl,Set.image_union,
    Set.image_singleton,Submodule.span_union,sup_assoc]

theorem mem_add (G : Family (Graver.Edge n)) (e : Graver.Edge n) :
    A.spans (add G e) e := by
  rw [spans,add_sys]
  exact Submodule.mem_sup_right (subset_span (Set.mem_singleton _))

theorem along (G : Family (Graver.Edge n)) (e : Graver.Edge n) :
    A.system G ≤ A.system (add G e) := by rw [add_sys]; exact le_sup_left

theorem unit (G : Family (Graver.Edge n)) (e : Graver.Edge n) :
    A.rank (add G e) ≤ A.rank G + 1 := by
  rw [rank,rank,add_sys]
  have one : Module.finrank (FieldAt n) (span (FieldAt n) {row true e}) ≤ 1 := by
    simpa using (finrank_span_le_card (R := FieldAt n) ({row true e} : Set _))
  have := Submodule.finrank_sup_add_finrank_inf_eq (A.system G) (span (FieldAt n) {row true e})
  omega

theorem flat : A.spans G e ↔ A.system (add G e) = A.system G := by
  rw [add_sys,sup_eq_left,span_le,Set.singleton_subset_iff]
  rfl

theorem spans_iff : A.spans G e ↔ A.rank (add G e) = A.rank G := by
  rw [flat]
  exact ⟨fun h => by rw [rank,rank,h],
    fun h => (Submodule.eq_of_le_of_finrank_eq (A.along _ _) h.symm).symm⟩

theorem grows : ¬ A.spans G e ↔ A.rank (add G e) = A.rank G + 1 := by
  rw [spans_iff]
  have lo : A.rank G ≤ A.rank (add G e) := Submodule.finrank_mono (A.along G e)
  have hi := A.unit G e
  omega

theorem two_iff : A.two G e f ↔ ¬ A.spans G e ∧ ¬ A.spans (add G e) f := by
  rw [two,grows,grows]
  have h₁ := A.unit G e
  have h₂ := A.unit (add G e) f
  omega

theorem swap : A.two G e f ↔ A.two G f e := by
  have eq : add (add G e) f = add (add G f) e := by
    funext g
    unfold Spokes.add
    apply propext
    tauto
  rw [two,two,eq]

theorem of_parallel (ne : ¬ A.spans G g) (par : ¬ A.two G e g) (h : A.two G e f) :
    A.two G g f := by
  obtain ⟨em,fm⟩ := (A.two_iff).mp h
  rw [A.two_iff] at par
  have cg : A.spans (add G e) g := by tauto
  have le : A.system (add G g) ≤ A.system (add G e) := by
    rw [add_sys]
    exact sup_le (A.along _ _) (span_le.mpr (Set.singleton_subset_iff.mpr cg))
  exact A.two_iff.mpr ⟨ne,fun hn => fm (le hn)⟩

end Graver.CofactorFan.Extra

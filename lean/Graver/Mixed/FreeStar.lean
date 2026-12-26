import Graver.Mixed.Restore
import Graver.Mixed.Series
import Graver.Comparison.Table

noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution Twin
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {B A : Family (Graver.Edge n)} {x c j v : Fin n}


theorem free_star (ext : Comparison.XandV) (h : FirstFailure n) (b : Witness B)
    (low : valence B x = 5) (a : ¬ HasPivot B x)
    (other : valence B j = 5) (ne : j ≠ x) (inc : incl (without B x) A)
    (off : incl A (oldPairs x)) (same : neighbors A j = neighbors B j)
    (miss : ¬ ∀ e, onSet (neighbors B j) e → (spatial n).spans A e) :
    spatial n A = spatial n (without A j) + valence A j := by
  have old (e) (he : onSet (neighbors A j) e) : ¬ touches e x := by
    rw [same] at he
    exact fun t => outside h b low a other (inside he t)
  have agree := h.isolated A x (fun _ m => away.mp (off _ m))
  have lift (e) (he : onSet (neighbors A j) e) (sp : (cofactor n).spans A e) :
      (spatial n).spans A e := by
    unfold Spokes.Rank.spans
    rw [agree,h.isolated _ x]
    · exact sp
    rintro f (hf|rfl)
    · exact away.mp (off _ hf)
    exact old _ he
  have free : valence A j = 5 := by rw [← card_neighbors,same,card_neighbors,other]
  have two : cofactor n (without A j) + 2 ≤ cofactor n (filled A j) := by
    by_contra! small
    apply miss
    rw [← same]
    intro e he
    exact lift e he (Comparison.small_gain_span ext free (by omega) e he)
  rw [agree,h.isolated (without A j) x (fun _ m => away.mp (off _ m.1)),free]
  apply Comparison.five_gain ext free two
  intro T sub four
  by_contra! fixed
  apply miss
  apply restore h b low a other ne inc (T:=T) (by rw [← same]; exact sub) four
  intro e he
  apply lift _ ⟨sub he.1,sub he.2⟩
  exact (cofactor n).spans_mono (fun _ m => m.1) (fixed e he)

theorem enlarged {j : Fin n} (xj : x ≠ j) (out : x ∉ neighbors B j)
    (away : j ∉ (neighbors B c).erase v) :
    neighbors (L B x c v) j = neighbors B j := by
  have eq : neighbors (L B x c v) j = neighbors (without B x) j := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨ne,e,hj|hj,hk,ht⟩ := (One.graph_adj _ _ _).mp hi
      · exact (One.graph_adj _ _ _).mpr ⟨ne,e,hj,hk,ht⟩
      exact (away (inside hj hk)).elim
    exact Comparison.neighbor_mono (fun _ m => .inl m) _
  rw [eq,deleted_neighbors xj,erase_eq_of_not_mem out]

theorem missing (out : x ∉ neighbors B j)
    (avoid : ¬ incl (onSet ((neighbors B j).erase v)) (retainedFlat B x c v)) :
    ¬ ∀ e, onSet (neighbors B j) e → (spatial n).spans (L B x c v) e := by
  intro fix
  apply avoid
  intro e he
  have m : onSet (neighbors B j) e := ⟨(mem_erase.mp he.1).2,(mem_erase.mp he.2).2⟩
  exact ⟨⟨away.mpr fun t => out (inside m t),fix e m⟩,
    fun t => (mem_erase.mp (inside he t)).1 rfl⟩

end Graver.Mixed

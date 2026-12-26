import Graver.Mover.Single
import Graver.Distribution.Move
import Graver.Several.Ratio
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Mover Twin Isolated Stack Matrix
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {i b : Fin n}
set_option maxHeartbeats 900000

theorem trim {W : Family (Edge n)} {T : Finset (Fin n)} {k : Fin n}
    (oldW : incl W (oldPairs i)) {u : Velocity n} (hu : u ∈ velocities W)
    (pin : ∀ v ∈ T, component u v = 0) :
    ∃ w ∈ kept W T i k, ∀ v ∈ Stack.remain i k, ∀ j, w (v,j) = component u v j := by
  let a := Stack.remain i k
  let w : Loads n := fun x => if x.1 ∈ a then component u x.1 x.2 else 0
  refine ⟨w,pinned_iff.mpr ⟨?_,?_⟩,fun v hv j => by simp [w,a,hv]⟩
  · intro v hv j
    rcases hv with hv|hv
    · simp [w,a,hv]
    · simp [w,pin v hv]
  · intro e he
    have old := away.mp (oldW e he.1)
    have eq : loadRow e ⬝ᵥ w = loadRow e ⬝ᵥ (functional n).symm u := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.1 ∈ a
      · simp only [w,if_pos ht]
        rfl
      have ne₁ : t.1 ≠ e.val.1 := by
        intro eq
        exact ht ((Stack.rest_iff _).mpr
          ⟨fun h => old (.inl (eq.symm.trans h)),fun h => he.2 (.inl (eq.symm.trans h))⟩)
      have ne₂ : t.1 ≠ e.val.2 := by
        intro eq
        exact ht ((Stack.rest_iff _).mpr
          ⟨fun h => old (.inr (eq.symm.trans h)),fun h => he.2 (.inr (eq.symm.trans h))⟩)
      simp [loadRow,Zero.row,bar,ne₁,ne₂]
    rw [eq]
    change (functional n) ((functional n).symm u) (loadRow e) = _
    rw [LinearEquiv.apply_symm_apply]
    exact Stack.killEdge hu he.1


theorem delete_eq (w : Witness B) (li : valence B i = 5) (lb : valence B b = 5) :
    spatial n (without (W B i) b) = spatial n (doubleDelete B i b) := by
  let R := retained touches (fun v => v = i ∨ v = b)
  have eq : meet B R = doubleDelete B i b := by
    funext e
    simp only [doubleDelete,without,meet,removeVertex,R,retained]
    apply propext
    constructor
    · exact fun h => ⟨⟨h.1,h.2 i (.inl rfl)⟩,h.2 b (.inr rfl)⟩
    rintro ⟨⟨m,x⟩,y⟩
    refine ⟨m,?_⟩
    rintro a (rfl|rfl)
    · exact x
    exact y
  have le : incl (doubleDelete B i b) (without (W B i) b) :=
    fun _ g => ⟨⟨away.mpr g.1.2,(spatial _).spans_of_mem g.1⟩,g.2⟩
  have test (e) (he : without (W B i) b e) : (spatial n).spans (doubleDelete B i b) e := by
    have ok : R e := by
      rintro v (rfl|rfl)
      · exact away.mp he.1.1
      exact he.2
    rw [← eq]
    exact (w.deletion _ (by rintro v (rfl|rfl); exact li; exact lb) e ok).mp
      ((spatial _).spans_mono (fun _ a => a.1) he.1.2)
  apply le_antisymm _ ((spatial n).mono le)
  have sub : incl (without (W B i) b) (join (doubleDelete B i b) (without (W B i) b)) :=
    fun _ a => .inr a
  exact ((spatial _).mono sub).trans_eq ((spatial _).join_spanned (listing n)
    (by simp [listing]) test)

theorem four_dim (h : FirstFailure n) (w : Witness B)
    (li : valence B i = 5) (lb : valence B b = 5) (ne : i ≠ b)
    (off : b ∉ neighbors B i) {T : Finset (Fin n)} (sub : T ⊆ remain i b)
    (big : 3 ≤ T.card) (clique : incl (onSet T) (W B i)) :
    finrank (FieldAt n) (kept (W B i) T i b) = 4 := by
  have inc : incl (without (W B i) b) (completeRest i b) := by
    intro e he
    have a := away.mp he.1.1
    exact ⟨(rest_iff _).mpr ⟨fun h => a (.inl h),fun h => he.2 (.inl h)⟩,
      (rest_iff _).mpr ⟨fun h => a (.inr h),fun h => he.2 (.inr h)⟩⟩
  have cl : incl (onSet T) (without (W B i) b) :=
    fun _ g => ⟨clique _ g,fun t => ((rest_iff _).mp (sub (inside g t))).2 rfl⟩
  rw [kept,pinned_dimension sub big cl inc]
  have num := dimension inc
  rw [delete_eq w li lb] at num
  have deg : valence (without B i) b = 5 := by
    have no : i ∉ neighbors B b := fun m => off (Distribution.flip m)
    rw [← card_neighbors,deleted_neighbors ne,erase_eq_of_not_mem no,card_neighbors,lb]
  have old : spatial n (doubleDelete B i b) = size (doubleDelete B i b) := by
    rw [h.isolated _ b (fun _ he => he.2),w.hereditary (fun _ he => he.1.1)]
  have size1 := partition B i
  have size2 := partition (without B i) b
  have total := cofactor_full (n:=n) (by have := first_large h; omega)
  have eq := w.full
  have free := w.free
  have bigN := first_large h
  have card : (remain i b).card = n - 2 := by
    rw [remain,card_erase_of_mem (by simp [Ne.symm ne] : b ∈ univ.erase i),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  rw [completeRest,Complete.formula (spatial_rules n),card,if_neg (by omega),old,doubleDelete] at num
  omega

end Graver.Several

import Graver.Frame.Loss

/-! Drop degree-three neighbors successively in the graph with all lows
removed. This avoids choosing coefficients of an equilibrium stress. -/
noncomputable section
namespace Graver.Distribution
open Spokes Complete Finset Stack
open scoped Classical
variable {n : ℕ} {A B : Family (Edge n)} {v u : Fin n} {e : Edge n}

theorem restrict_neighbors (sub : incl A B) (v : Fin n) :
    neighbors A v ⊆ neighbors B v := by
  intro i hi
  obtain ⟨ne,f,hf,a,b⟩ := (One.graph_adj _ _ _).mp hi
  exact (One.graph_adj _ _ _).mpr ⟨ne,f,sub _ hf,a,b⟩

theorem restrict_valence (sub : incl A B) (v : Fin n) :
    valence A v ≤ valence B v := by
  rw [← card_neighbors,← card_neighbors]
  exact card_le_card (restrict_neighbors sub v)

theorem restore (d : valence A u ≤ 3) :
    spatial n A = spatial n (without A u) + valence A u :=
  (spatial_rules n).zeroExtension _ _ d

theorem prune (d : valence A u ≤ 3) (off : ¬ touches e u)
    (sp : (spatial n).spans A e) : (spatial n).spans (without A u) e := by
  have eq : without (add A e) u = add (without A u) e := by
    funext f
    apply propext
    constructor
    · rintro ⟨h|rfl,t⟩
      · exact .inl ⟨h,t⟩
      exact .inr rfl
    rintro (h|rfl)
    · exact ⟨.inl h.1,h.2⟩
    exact ⟨.inr rfl,off⟩
  have deg : valence (add A e) u = valence A u := by
    rw [incidence,incidence]
    congr 1
    ext f
    simp only [mem_filter,mem_univ,true_and,add]
    by_cases h : f = e
    · subst f; simp [off]
    simp [h]
  unfold Spokes.Rank.spans at *
  rw [restore (deg.le.trans d),deg,eq,restore d] at sp
  omega

theorem support (sp : (spatial n).spans A e) (atV : touches e v) :
    ∃ i ∈ neighbors A v, touches e i ∨ 4 ≤ valence A i := by
  by_contra! bad
  suffices aux : ∀ S : Finset (Fin n), ∀ T : Family (Edge n), incl T A →
      neighbors T v = S → (spatial n).spans T e → False from
    aux _ A (fun _ h => h) rfl sp
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro T sub emp span
    have d : valence T v = 0 := by rw [← card_neighbors,emp,card_empty]
    have eq : without (add T e) v = without T v := by
      funext f
      apply propext
      constructor
      · rintro ⟨a|rfl,b⟩
        · exact ⟨a,b⟩
        exact (b atV).elim
      exact fun h => ⟨.inl h.1,h.2⟩
    have ne : ¬ T e := by
      intro he
      rw [incidence] at d
      have : 0 < (univ.filter fun f => T f ∧ touches f v).card :=
        card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he,atV⟩⟩
      omega
    have high := partition (add T e) v
    rw [eq,grows ne] at high
    have low := partition T v
    have k : valence (add T e) v = 1 := by omega
    unfold Spokes.Rank.spans at span
    rw [restore (by omega : valence (add T e) v ≤ 3),k,eq,
      restore (by omega : valence T v ≤ 3),d] at span
    omega
  | @insert i S hi ih =>
    intro T sub eq span
    have mi : i ∈ neighbors A v := restrict_neighbors sub _ (by rw [eq]; simp)
    have ne : i ≠ v := fun h => off_neighbors (h ▸ mi)
    obtain ⟨off,d⟩ := bad i mi
    refine ih (without T i) (fun _ h => sub _ h.1) ?_
      (prune ((restrict_valence sub i).trans (by omega)) off span)
    rw [deleted_neighbors ne,eq,erase_insert hi]

end Graver.Distribution

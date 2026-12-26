import Graver.Distribution.Move

noncomputable section
namespace Graver.Distribution
open Spokes Complete Finset Bridge Sharing Twin
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {v i : Fin n}
  {M : Fin n → Finset (Fin n)} {E : Finset (Fin n) → Finset (Fin n)}

def six (B : Family (Edge n)) (T : Finset (Fin n)) := T.filter (fun v => valence B v = 6)

structure Recipients (B : Family (Edge n)) (E : Finset (Fin n) → Finset (Fin n)) : Prop where
  limit : ∀ i ∈ affineLows B, (six B (neighbors B i)).card ≤ 2
  pairs : ∀ i ∈ affineLows B, (six B (neighbors B i)).card = 2 →
    (E (neighbors B i)).card = 2 ∧ ∀ v ∈ E (neighbors B i),
      9 ≤ valence B v ∧ six B (neighbors B i) ⊆ neighbors B v

def plan (B : Family (Edge n)) (M : Fin n → Finset (Fin n))
    (E : Finset (Fin n) → Finset (Fin n)) : Routes n where
  half := M
  quarter i := if i ∈ affineLows B ∧ (six B (neighbors B i)).card ≠ 0
    then neighbors B i \ six B (neighbors B i) else ∅
  fifth i := if i ∈ affineLows B ∧ (six B (neighbors B i)).card = 0
    then neighbors B i else ∅
  eighth i := if i ∈ affineLows B ∧ (six B (neighbors B i)).card = 2
    then E (neighbors B i) else ∅

theorem sends (w : Witness B) (s : ∀ i, Selected B i (M i)) (r : Recipients B E)
    (j : Fin n) : (plan B M E).sends B j := by
  have sel := s j
  unfold Routes.sends Routes.Shape
  by_cases d : valence B j = 5
  · rw [if_pos d]
    by_cases a : HasPivot B j
    · left
      have c := (pair_info w sel ⟨d,a⟩).1
      simp [plan,low_iff,a,c]
    rw [Selected,if_neg (by simp [a])] at sel
    have mem := (low_iff B j).mpr ⟨d,a⟩
    have t := r.limit _ mem
    have card : (neighbors B j).card = 5 := card_neighbors.trans d
    have sub : six B (neighbors B j) ⊆ neighbors B j := filter_subset _ _
    rcases (show (six B (neighbors B j)).card = 0 ∨
        (six B (neighbors B j)).card = 1 ∨ (six B (neighbors B j)).card = 2 by omega)
      with z|z|z
    · exact .inr (.inl (by simp [-card_eq_zero,plan,mem,z,sel,card]))
    · exact .inr (.inr (.inl (by simp [-card_eq_zero,plan,mem,z,sel,card_sdiff sub,card])))
    exact .inr (.inr (.inr (by
      simp [-card_eq_zero,plan,mem,z,sel,card_sdiff sub,card,(r.pairs _ mem z).1])))
  rw [Selected,if_neg (by simp [d])] at sel
  simp [d,plan,sel,low_iff]

theorem sent8 :
    v ∈ (plan B M E).eighth i ↔ i ∈ affineLows B ∧
    (six B (neighbors B i)).card = 2 ∧ v ∈ E (neighbors B i) := by
  simp only [plan]
  split <;> simp_all

theorem sent45 :
    v ∈ (plan B M E).quarter i ∨ v ∈ (plan B M E).fifth i ↔
    i ∈ adjacentA B v ∧ valence B v ≠ 6 := by
  by_cases z : (six B (neighbors B i)).card = 0
  · have no : v ∈ neighbors B i → valence B v ≠ 6 := by
      intro hv eq
      have yes : v ∈ six B (neighbors B i) := mem_filter.mpr ⟨hv,eq⟩
      rw [card_eq_zero.mp z] at yes
      simp at yes
    by_cases h : i ∈ affineLows B <;> simp [-card_eq_zero,plan,z,adjacentA,h]
    exact no
  by_cases h : i ∈ affineLows B <;> simp [-card_eq_zero,plan,z,adjacentA,h]
  simp [six]
  tauto

theorem none (h : FirstFailure n) (w : Witness B) (p : PivotBounds B M) (r : Recipients B E)
    (d : valence B v ≤ 6) (j : Fin n) :
    v ∉ (plan B M E).half j ∧ v ∉ (plan B M E).quarter j ∧ v ∉ (plan B M E).fifth j ∧
    v ∉ (plan B M E).eighth j := by
  have no : ¬ (v ∈ (plan B M E).quarter j ∨ v ∈ (plan B M E).fifth j) := by
    rw [sent45]
    rintro ⟨mem,ne⟩
    obtain ⟨mj,vj⟩ := mem_filter.mp mem
    obtain ⟨low,a⟩ := (low_iff _ _).mp mj
    have := Stack.isolated h w low a (by simpa [neighbors] using vj : (graphOf B).Adj j v)
    omega
  refine ⟨fun hv => ?_,fun hv => no (.inl hv),fun hv => no (.inr hv),?_⟩
  · have := p.single j v hv
    omega
  rw [sent8]
  rintro ⟨mj,t,ve⟩
  have := ((r.pairs j mj t).2 v ve).1
  omega

end Graver.Distribution

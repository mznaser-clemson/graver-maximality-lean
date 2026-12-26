import Graver.Distribution.Bundles

noncomputable section
namespace Graver.Distribution
open Spokes Complete Finset Bridge Sharing Twin Bundles
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {v i : Fin n}
  {M : Fin n → Finset (Fin n)} {E : Finset (Fin n) → Finset (Fin n)}

theorem ordinary (d : 7 ≤ valence B v) :
    (plan B M E).ordinary v = (adjacentA B v).card := by
  let p := plan B M E
  have dis : Disjoint (senders p.quarter v) (senders p.fifth v) := by
    apply Finset.disjoint_left.mpr
    intro j h k
    rw [sending] at h k
    change v ∈ (plan B M E).quarter j at h
    change v ∈ (plan B M E).fifth j at k
    simp only [plan] at h k
    split at h <;> split at k <;> simp_all
  have eq : senders p.quarter v ∪ senders p.fifth v = adjacentA B v := by
    ext i
    rw [mem_union,sending,sending]
    exact sent45.trans (and_iff_left (by omega))
  rw [← eq,card_union_of_disjoint dis]
  rfl

theorem slots (w : Witness B) (ex : Exclusive B) (s : ∀ i, Selected B i (M i))
    (p : PivotBounds B M) {S : Finset (Fin n)} (b : Bundles B v S) :
    (senders M v).card + (adjacentA B v).card + 2 * (sizes B S).length ≤ valence B v ∧
    (0 < (senders M v).card →
      (senders M v).card + (adjacentA B v).card + 2 * (sizes B S).length = valence B v →
      (∀ a ∈ sizes B S, 3 ≤ a) → False) := by
  let D := senders M v ∪ adjacentA B v
  have dis : Disjoint (senders M v) (adjacentA B v) := by
    apply Finset.disjoint_left.mpr
    intro j hj aj
    exact ((low_iff _ _).mp (mem_filter.mp aj).1).2 (pivot_at (s j) (sending.mp hj)).2
  have low (j) (hj : j ∈ D) : valence B j = 5 ∧ j ∈ neighbors B v := by
    rcases mem_union.mp hj with a|a
    · have test := pivot_at (s j) (sending.mp a)
      exact ⟨test.1,flip ((pair_info w (s j) test).2.1 (sending.mp a))⟩
    exact ⟨((low_iff _ _).mp (mem_filter.mp a).1).1,flip (mem_filter.mp a).2⟩
  have free : Disjoint D (ends B S) := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    have := (low i hi).1
    have := (b.endpoint he).2.1
    omega
  have sub : D ∪ ends B S ⊆ neighbors B v := union_subset
    (fun i hi => (low _ hi).2) (fun i hi => (b.endpoint hi).1)
  have num : (D ∪ ends B S).card =
      (senders M v).card + (adjacentA B v).card + 2 * (sizes B S).length := by
    rw [card_union_of_disjoint free,b.length ex]
    unfold D
    rw [card_union_of_disjoint dis]
  refine ⟨num.symm.le.trans ((card_le_card sub).trans_eq card_neighbors),?_⟩
  intro pos full large
  have eq := eq_of_subset_of_card_le sub (card_neighbors.trans (num.trans full).symm).le
  obtain ⟨j,mj,d,sixcase⟩ := spare w s p pos
  rw [← eq] at mj
  rcases mem_union.mp mj with a|a
  · have := (low _ a).1
    omega
  obtain ⟨_,deg,t,ht,small⟩ := b.endpoint a
  have := large _ ht
  have := sixcase deg
  omega

theorem local_payments (w : Witness B) (ex : Exclusive B)
    (s : ∀ i, Selected B i (M i)) (p : PivotBounds B M) (r : Recipients B E)
    (d : 7 ≤ valence B v) : Nonempty ((plan B M E).Local v (valence B v)) := by
  let S := senders (plan B M E).eighth v
  have b : Bundles B v S := bundles r
  obtain ⟨count,blocked⟩ := slots w ex s p b
  refine ⟨⟨sizes B S,grouped B S,?_,?_,p.many v,?_,?_,b.high,?_⟩⟩
  · rw [ordinary d]; exact count
  · intro a ha
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp ha
    exact b.part w (mem_toList.mp hT)
  · rw [ordinary d]
    exact fun h _ => local_bound w ex h.le
  · rw [ordinary d]; exact p.mixed v
  · intro _ m
    rw [ordinary d]
    have pos : 0 < (senders M v).card := by
      change (senders M v).card = 4 at m
      omega
    exact fun h k => (blocked pos h k).elim

theorem route (h : FirstFailure n) (w : Witness B) (ex : Exclusive B)
    (s : ∀ i, Selected B i (M i)) (p : PivotBounds B M) (r : Recipients B E) :
    Nonempty (Routing B) := by
  classical
  exact ⟨⟨plan B M E, sends w s r,fun _ d => none h w p r d,
    fun _ d => Classical.choice (local_payments w ex s p r d)⟩⟩

end Graver.Distribution

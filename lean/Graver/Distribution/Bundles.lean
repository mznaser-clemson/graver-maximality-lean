import Graver.Distribution.Plan
noncomputable section
namespace Graver.Distribution
open Spokes Complete Finset Bridge Sharing Twin
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {v i : Fin n}
  {M : Fin n → Finset (Fin n)} {E : Finset (Fin n) → Finset (Fin n)}

structure Bundles (B : Family (Edge n)) (v : Fin n) (S : Finset (Fin n)) : Prop where
  info : ∀ i ∈ S, i ∈ affineLows B ∧ (six B (neighbors B i)).card = 2 ∧
    9 ≤ valence B v ∧ six B (neighbors B i) ⊆ neighbors B v

theorem bundles (r : Recipients B E) :
    Bundles B v (senders (plan B M E).eighth v) := by
  constructor
  intro j hj
  obtain ⟨a,t,e⟩ := sent8.mp (sending.mp hj)
  exact ⟨a,t,(r.pairs _ a t).2 v e⟩

namespace Bundles
variable {S : Finset (Fin n)} {T : Finset (Fin n)}

def names (B : Family (Edge n)) (S : Finset (Fin n)) := S.image (neighbors B)
def members (B : Family (Edge n)) (S T : Finset (Fin n)) := S.filter (fun i => neighbors B i = T)
def sizes (B : Family (Edge n)) (S : Finset (Fin n)) :=
  (names B S).toList.map fun T => (members B S T).card
def ends (B : Family (Edge n)) (S : Finset (Fin n)) := (names B S).biUnion (six B)

theorem grouped (B : Family (Edge n)) (S : Finset (Fin n)) :
    (sizes B S).sum = S.card := by
  unfold sizes
  rw [← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  exact (card_eq_sum_card_fiberwise (f:=neighbors B) (s:=S) (t:=names B S)
    (fun i hi => mem_image_of_mem _ hi)).symm

theorem part (b : Bundles B v S) (w : Witness B) (ht : T ∈ names B S) :
    (members B S T).card ≤ 4 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have sub : members B S (neighbors B i) ⊆ group B i := by
    intro j hj
    obtain ⟨m,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(b.info j m).1,e⟩
  exact (card_le_card sub).trans (group_bound w ((low_iff _ _).mp (b.info i hi).1).1)

theorem distinct (b : Bundles B v S) (ex : Exclusive B) :
    (↑(names B S) : Set _).PairwiseDisjoint (six B) := by
  intro T ht U hu ne
  apply Finset.disjoint_left.mpr
  intro u t s
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  obtain ⟨ui,d⟩ := mem_filter.mp t
  exact ne (ex u (by omega) i (mem_filter.mpr ⟨(b.info i hi).1,ui⟩)
    j (mem_filter.mpr ⟨(b.info j hj).1,(mem_filter.mp s).1⟩))

theorem length (b : Bundles B v S) (ex : Exclusive B) :
    (ends B S).card = 2 * (sizes B S).length := by
  rw [ends,card_biUnion (b.distinct ex),sizes,List.length_map,length_toList]
  have eq : (∑ T ∈ names B S, (six B T).card) = ∑ _T ∈ names B S, 2 := by
    apply sum_congr rfl
    intro T ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (b.info i hi).2.1
  rw [eq,sum_const,smul_eq_mul,mul_comm]

theorem endpoint (b : Bundles B v S) (hu : i ∈ ends B S) :
    i ∈ neighbors B v ∧ valence B i = 6 ∧ ∃ a ∈ sizes B S, a + valence (core B) i ≤ 6 := by
  obtain ⟨T,ht,u⟩ := mem_biUnion.mp hu
  have d := (mem_filter.mp u).2
  obtain ⟨j,hj,eq⟩ := mem_image.mp ht
  subst T
  refine ⟨(b.info _ hj).2.2.2 u,d, (members B S (neighbors B j)).card,
    List.mem_map.mpr ⟨_,mem_toList.mpr ht,rfl⟩,?_⟩
  rw [← d]
  refine counts _ (fun a ha => ((low_iff _ _).mp (b.info _ (mem_filter.mp ha).1).1).1) ?_
  intro a ha
  apply flip
  rw [(mem_filter.mp ha).2]
  exact (mem_filter.mp u).1

theorem high (b : Bundles B v S) (ne : sizes B S ≠ []) : 9 ≤ valence B v := by
  by_cases h : S.Nonempty
  · obtain ⟨j,hj⟩ := h
    exact (b.info j hj).2.2.1
  exact (ne (by simp [sizes,names,not_nonempty_iff_eq_empty.mp h])).elim

end Bundles
end Graver.Distribution

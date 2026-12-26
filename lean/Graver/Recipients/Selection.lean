import Graver.Recipients.Degrees
import Graver.Distribution.Result

/-! Actual graph conclusions and simultaneous choice for a twin group. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open Distribution
open scoped Classical
set_option maxHeartbeats 550000
variable {n : ℕ} {G : Family (Edge n)} {i a b v : Fin n}

def first (G : Family (Edge n)) (i v : Fin n) := (neighbors G i).erase v
def second (G : Family (Edge n)) (i v : Fin n) := (neighbors G v).erase i

theorem reverse_neighbor (h : a ∈ neighbors G b) : b ∈ neighbors G a := by
  obtain ⟨ne,e,he,x,y⟩ := (One.graph_adj _ _ _).mp h
  exact (One.graph_adj _ _ _).mpr ⟨ne.symm,e,he,y,x⟩

theorem first_neighbors
    (dis : Disjoint (first G i v) (second G i v)) (ha : a ∈ first G i v) :
    neighbors (doubleDelete G i v) a = (neighbors G a).erase i := by
  obtain ⟨av,ai⟩ := mem_erase.mp ha
  have ia := ((One.graph_adj _ _ _).mp ai).1
  have out : v ∉ neighbors G a := fun m =>
    Finset.disjoint_left.mp dis ha (mem_erase.mpr ⟨ia.symm,reverse_neighbor m⟩)
  rw [doubleDelete,deleted_neighbors av.symm,deleted_neighbors ia,
    erase_eq_of_not_mem (fun h => out (mem_erase.mp h).2)]

theorem first_count (dis : Disjoint (first G i v) (second G i v))
    (ha : a ∈ first G i v) :
    valence (doubleDelete G i v) a + 1 = valence G a := by
  have edge := reverse_neighbor (mem_erase.mp ha).2
  rw [← card_neighbors,first_neighbors dis ha,card_erase_add_one edge,card_neighbors]

theorem second_le (hb : b ∈ second G i v) :
    valence (doubleDelete G i v) b + 1 ≤ valence G b := by
  have vb := ((One.graph_adj _ _ _).mp (mem_erase.mp hb).2).1
  have mem := reverse_neighbor (mem_erase.mp hb).2
  have sub : incl (doubleDelete G i v) (without G v) := fun _ m => ⟨m.1.1,m.2⟩
  have cnt := card_le_card (neighbor_mono sub b)
  rw [deleted_neighbors vb] at cnt
  rw [← card_neighbors,← card_neighbors (B:=G),← card_erase_add_one mem]
  exact Nat.add_le_add_right cnt 1

/-- The pointwise recipient conclusion for two particular sixes. -/
def Local (G : Family (Edge n)) (i v a : Fin n) : Prop :=
  neighbors G a = neighbors G v ∧
    (∀ z ∈ first G i v, z ≠ a → 8 ≤ valence G z) ∧
    ∃ S ⊆ second G i v, S.card = 2 ∧ ∀ b ∈ S, 9 ≤ valence G b

theorem local_of_three (law : FlatFormula n) (h : FirstFailure n)
    (vi : v ∈ neighbors G i) (ha : a ∈ first G i v) (deg : valence G a = 6)
    {W : Type} [AddCommGroup W] [Module (FieldAt n) W] [FiniteDimensional (FieldAt n) W]
    {x : Col n} {Q : W →ₗ[FieldAt n] Form n}
    {M : (second G i v) → W →ₗ[FieldAt n] DualCol n}
    {c : (second G i v) → FieldAt n} {d : W →ₗ[FieldAt n] DualCol n}
    (g : StackHyp (first G i v) (second G i v) x Q M)
    (eq : ∀ b, M b = c b • d)
    (model : CrossModel (doubleDelete G i v) (first G i v) (second G i v) Q c d)
    (rank : finrank (FieldAt n) (LinearMap.range d) = 3) :
    Local G i v a := by
  obtain ⟨dis,two,_⟩ := g.consequences eq
  have off : incl (doubleDelete G i v) (oldPairs i) := fun _ m => away.mpr m.1.2
  have ia : i ∉ first G i v := fun m => off_neighbors (mem_erase.mp m).2
  have ib : i ∉ second G i v := by simp [second]
  have degree := first_count dis ha
  obtain ⟨neigh,high,recips⟩ := rank_three_degrees law h off ia ib dis model two g eq rank ha
    (by omega)
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq two
  refine ⟨?_,?_,S,sub.trans (active_sub c),card,?_⟩
  · have ai := reverse_neighbor (mem_erase.mp ha).2
    have iv := reverse_neighbor vi
    rw [first_neighbors dis ha] at neigh
    exact (insert_erase ai).symm.trans ((congrArg (insert i) neigh).trans (insert_erase iv))
  · intro z hz ne
    have := high _ hz ne
    have := first_count dis hz
    omega
  · intro y hy
    have := recips _ (sub hy)
    have := second_le (active_sub c (sub hy))
    omega

/-- This choice is indexed by a neighborhood rather than by its center.
Consequently twins share the very same two eighth-unit recipients. -/
theorem choose_recipients
    (pointwise : ∀ i ∈ affineLows G, ∀ v ∈ six G (neighbors G i), ∀ a ∈ first G i v,
      valence G a = 6 → Local G i v a) :
    ∃ E, Distribution.Recipients G E := by
  have shape (i) (hi : i ∈ affineLows G) (cnt : 2 ≤ (six G (neighbors G i)).card) :
      (six G (neighbors G i)).card = 2 ∧ ∃ S : Finset (Fin n), S.card = 2 ∧
        ∀ b ∈ S, 9 ≤ valence G b ∧ six G (neighbors G i) ⊆ neighbors G b := by
    obtain ⟨v,hv,a,ha,va⟩ := one_lt_card.mp cnt
    have fa : a ∈ first G i v := mem_erase.mpr ⟨va.symm,(mem_filter.mp ha).1⟩
    obtain ⟨neigh,high,S,sub,card,large⟩ := pointwise i hi v hv a fa (mem_filter.mp ha).2
    have exactPair : six G (neighbors G i) = {v,a} := by
      apply Subset.antisymm _ (insert_subset hv (singleton_subset_iff.mpr ha))
      intro z hz
      obtain ⟨mem,deg⟩ := mem_filter.mp hz
      by_cases eq : z = v
      · simp [eq]
      by_cases eq' : z = a
      · simp [eq']
      have huge := high z (mem_erase.mpr ⟨eq,mem⟩) eq'
      omega
    refine ⟨by rw [exactPair,card_pair va],S,card,fun b hb => ⟨large _ hb,?_⟩⟩
    have vb : b ∈ neighbors G v := (mem_erase.mp (sub hb)).2
    rw [exactPair]
    exact insert_subset (reverse_neighbor vb)
      (singleton_subset_iff.mpr (reverse_neighbor (by rw [neigh]; exact vb)))
  have pick (T : Finset (Fin n)) : ∃ S : Finset (Fin n), (∃ i ∈ affineLows G, T = neighbors G i) →
      (six G T).card = 2 → S.card = 2 ∧ ∀ b ∈ S, 9 ≤ valence G b ∧ six G T ⊆ neighbors G b := by
    by_cases has : (∃ i ∈ affineLows G, T = neighbors G i) ∧ (six G T).card = 2
    · obtain ⟨⟨i,m,rfl⟩,hc⟩ := has
      obtain ⟨S,hS⟩ := (shape i m hc.ge).2
      exact ⟨S,fun _ _ => hS⟩
    exact ⟨∅,fun a b => (has ⟨a,b⟩).elim⟩
  choose E he using pick
  refine ⟨E,?_,fun i hi cnt => he _ ⟨i,hi,rfl⟩ cnt⟩
  intro i hi
  by_cases q : 2 ≤ (six G (neighbors G i)).card
  · exact (shape i hi q).1.le
  omega

end Graver.Recipients

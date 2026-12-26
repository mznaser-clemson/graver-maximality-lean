import Graver.FlatProof.LowDrop

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

def active (F : Family (Graver.Edge n)) : Finset (Fin n) := univ.filter fun i => 0 < valence F i

theorem has : v ∈ active F ↔ ∃ e, F e ∧ touches e v := by
  simp only [active,mem_filter,mem_univ,true_and,incidence,card_pos,Finset.Nonempty]

theorem positive : v ∈ active F ↔ 0 < valence F v := by simp [active]

theorem active_join (F G : Family (Graver.Edge n)) : active (join F G) = active F ∪ active G := by
  ext i
  simp only [mem_union,has,join,or_and_right,exists_or]

theorem endpoints : incl F (onSet (active F)) :=
  fun e m => ⟨has.mpr ⟨e,m,.inl rfl⟩,has.mpr ⟨e,m,.inr rfl⟩⟩

theorem active_mono (inc : incl F G) : active F ⊆ active G := by
  intro v h
  obtain ⟨e,m,t⟩ := has.mp h
  exact has.mpr ⟨e,inc _ m,t⟩

theorem active_size (cyc : Cyclic F) (ne : ∃ e, F e) :
    5 ≤ (active F).card := by
  obtain ⟨e,m⟩ := ne
  let i := e.val.1
  have hi : i ∈ active F := has.mpr ⟨e,m,.inl rfl⟩
  have big := degree_four cyc (positive.mp hi)
  have sub : insert i (neighbors F i) ⊆ active F := by
    apply insert_subset hi
    intro j hj
    obtain ⟨_,f,hf,_,t⟩ := (One.graph_adj _ _ _).mp hj
    exact has.mpr ⟨f,hf,t⟩
  have le := card_le_card sub
  rw [card_insert_of_not_mem off_neighbors,card_neighbors] at le
  omega

theorem rank_active (cyc : Cyclic F) (ne : ∃ e, F e) :
    cofactor n F + 6 ≤ 3 * (active F).card := by
  have big := active_size cyc ne
  have le := (cofactor n).mono (endpoints (F:=F))
  rw [Complete.formula (cofactor_rules n),if_neg (by omega)] at le
  omega

theorem handshake (F : Family (Graver.Edge n)) : ∑ v, valence F v = 2 * size F := by
  simp_rw [← degreeOf]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges,sizeOfGraph]

def cost (F : Family (Graver.Edge n)) (v : Fin n) := cofactor n F - cofactor n (without F v)

theorem cost_eq (F : Family (Graver.Edge n)) (v : Fin n) :
    cost F v + cofactor n (without F v) = cofactor n F :=
  Nat.sub_add_cancel ((cofactor n).mono (fun _ h => h.1))

theorem cost_min (cyc : Cyclic F) (m : v ∈ active F) : 3 ≤ cost F v := by
  have degree := degree_four cyc (positive.mp m)
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (s:=neighbors F v) (n:=3) (by rw [card_neighbors];omega)
  have d : valence (keep F v T) v = 3 := by rw [← card_neighbors,keep_neighbors sub,card]
  have eq := (cofactor_rules n).zeroExtension _ _ d.le
  rw [keep_old] at eq
  change cofactor n (keep F v T) = cofactor n (without F v) + valence (keep F v T) v at eq
  have le := (cofactor n).mono (show incl (keep F v T) F from fun _ m => m.1)
  unfold cost
  omega

theorem strict_cost (cyc : Cyclic F) (m : v ∈ active F) : cost F v + 1 ≤ valence F v := by
  have := strict cyc (positive.mp m)
  have eq := cost_eq F v
  omega

theorem zero_cost (m : v ∉ active F) : cost F v = 0 := by
  have eq : without F v = F := by
    funext e
    exact propext ⟨And.left,fun h => ⟨h,fun t => m (has.mpr ⟨e,h,t⟩)⟩⟩
  rw [cost,eq,Nat.sub_self]

theorem sum_cost (F : Family (Graver.Edge n)) :
    (∑ v, cost F v) = ∑ v ∈ active F, cost F v :=
  (sum_subset (subset_univ _) (fun _ _ h => zero_cost h)).symm

end Graver.FlatProof

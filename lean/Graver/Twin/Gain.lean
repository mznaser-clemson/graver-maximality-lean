import Graver.Twin.Replacement
import Graver.Bridge.Twins

/-! Extremality of the chosen witness and the gain-one conclusion. -/

noncomputable section
namespace Graver.Twin
open Spokes Complete Generic Bridge Spatial Stack Module Submodule Finset
open scoped Classical

section Score
variable {A B : Type} [DecidableEq A] [DecidableEq B]

private def count (S : Finset A) (f : A → B) (v : A) := (S.filter fun u => f u = f v).card
private def score (S : Finset A) (f : A → B) := ∑ v ∈ S, count S f v

private theorem erase_score {S : Finset A} {j : A} (m : j ∈ S) (f : A → B) :
    score S f + 1 = score (S.erase j) f + 2 * count S f j := by
  let T := S.erase j
  have base (v : A) :
      count S f v = (if f j = f v then 1 else 0) + count T f v := by
    simp only [count,card_filter,T]
    exact (add_sum_erase _ _ m).symm
  have eq : count S f j = 1 + count T f j := by simpa using base j
  have extra : (∑ v ∈ T, if f j = f v then 1 else 0) = count T f j := by
    simp only [count,card_filter,eq_comm]
  have sum : score S f = count S f j + (count T f j + score T f) := by
    unfold score
    rw [← add_sum_erase _ _ m]
    congr 1
    rw [← extra,← sum_add_distrib]
    exact sum_congr rfl fun v _ => base v
  change score S f + 1 = score T f + 2 * count S f j
  omega

private theorem improve_score {S : Finset A} {i j : A} (mj : j ∈ S)
    (f g : A → B) (diff : f i ≠ f j) (new : g j = f i)
    (same : ∀ x ∈ S, x ≠ j → g x = f x) (size : count S f j ≤ count S f i) :
    score S f < score S g := by
  have eq : score (S.erase j) g = score (S.erase j) f := by
    unfold score
    apply sum_congr rfl
    intro v hv
    unfold count
    congr 1
    apply filter_congr
    intro x hx
    rw [same v (mem_erase.mp hv).2 (mem_erase.mp hv).1,same x (mem_erase.mp hx).2 (mem_erase.mp hx).1]
  have more : count S g j = count S f i + 1 := by
    have enlarged : S.filter (fun u => g u = g j) = insert j (S.filter (fun u => f u = f i)) := by
      ext x
      rw [mem_filter,mem_insert,mem_filter,new]
      by_cases xj : x = j
      · subst x
        simp [mj,new]
      by_cases hx : x ∈ S
      · simp [hx,xj,same x hx xj]
      simp [hx,xj]
    unfold count
    rw [enlarged,card_insert_of_not_mem (by simp [Ne.symm diff])]
  have base := erase_score mj f
  have end' := erase_score mj g
  omega

end Score

variable {n : ℕ} {G D : Family (Edge n)} {i j : Fin n}

def group (G : Family (Edge n)) (i : Fin n) : Finset (Fin n) :=
  (affineLows G).filter (fun a => neighbors G a = neighbors G i)

theorem group_bound (w : Witness G) (li : valence G i = 5) :
    (group G i).card ≤ 4 :=
  twin_bound w (U:=neighbors G i) (card_neighbors.trans li)
    (fun _ ha => (mem_filter.mp ha).2)

private theorem score_eq (G : Family (Edge n)) :
    twinScore affineLows G = score (affineLows G) (neighbors G) := by
  have eq (u : Fin n) : (graphOf G).neighborSet u = ↑(neighbors G u) := by
    ext v
    simp [neighbors]
  unfold twinScore score count
  apply sum_congr rfl
  intro v _
  congr 1
  apply filter_congr
  intro u _
  rw [eq,eq,Finset.coe_inj]

theorem low_iff (G : Family (Edge n)) (i : Fin n) :
    i ∈ affineLows G ↔ valence G i = 5 ∧ ¬ HasPivot G i := by simp [affineLows]

private theorem still_low (w : Witness G) (d : Witness D) (low : valence G j = 5)
    (low' : valence D j = 5) (del : without D j = without G j)
    {a b : Fin n} (prior : a ∈ affineLows G) (off : j ∉ neighbors G a)
    (eq : neighbors D b = neighbors G a) : b ∈ affineLows D := by
  obtain ⟨degree,no⟩ := (low_iff _ _).mp prior
  rw [low_iff,← card_neighbors,eq,card_neighbors]
  refine ⟨degree,?_⟩
  rintro ⟨T,three,insideD,pivot⟩
  have insideG : T ⊆ neighbors G a := eq ▸ (show T ⊆ neighbors D b from insideD)
  apply no
  refine ⟨T,three,insideG,fun e he => ?_⟩
  have old : oldPairs j e := away.mpr (fun t => off (insideG (inside he t)))
  rw [retained_one w low old,← del,← retained_one d low' old]
  exact pivot e he

private theorem still_neighbors (h : FirstFailure n) (w : Witness G)
    (li : valence G i = 5) (ai : ¬ HasPivot G i) (lj : valence G j = 5)
    (a : Fin n) (ha : a ∈ affineLows G) (ne : a ≠ j) :
    neighbors (clone G i j) a = neighbors G a := by
  obtain ⟨la,aa⟩ := (low_iff _ _).mp ha
  have off : j ∉ neighbors (clone G i j) a := by
    intro m
    obtain ⟨aj,e,he,s,t⟩ := (One.graph_adj _ _ _).mp m
    have mem : a ∈ neighbors (clone G i j) j := (One.graph_adj _ _ _).mpr ⟨aj.symm,e,he,t,s⟩
    rw [clone_neighbors (not_neighbor h w li lj ai)] at mem
    exact not_neighbor h w li la ai mem
  rw [← star_after ne off,clone_delete,star_after ne (not_neighbor h w la lj aa)]

theorem clone_impossible (h : FirstFailure n)
    (best : Best (typeCount affineLows) (twinScore affineLows) G)
    (li : valence G i = 5) (lj : valence G j = 5) (ai : ¬ HasPivot G i)
    (aj : ¬ HasPivot G j) (diff : neighbors G i ≠ neighbors G j)
    (large : (group G j).card ≤ (group G i).card) (d : Witness (clone G i j)) : False := by
  have w := best.1
  have nj := not_neighbor h w li lj ai
  have eq := clone_neighbors nj
  have deg : valence (clone G i j) j = 5 := by rw [← card_neighbors,eq,card_neighbors,li]
  have same := still_neighbors h w li ai lj
  have sub : affineLows G ⊆ affineLows (clone G i j) := by
    intro a ha
    by_cases ne : a = j
    · subst a
      exact still_low w d lj deg (clone_delete _ _ _) ((low_iff _ _).mpr ⟨li,ai⟩) nj eq
    obtain ⟨la,aa⟩ := (low_iff _ _).mp ha
    exact still_low w d lj deg (clone_delete _ _ _) ha (not_neighbor h w la lj aa) (same a ha ne)
  have le := card_le_card sub
  rcases best.2 _ d with small|⟨card,score_le⟩
  · exact (not_lt_of_ge le) small
  have all := eq_of_subset_of_card_le sub card.le
  rw [score_eq,score_eq,← all] at score_le
  have strict := improve_score ((low_iff _ _).mpr ⟨lj,aj⟩)
    (neighbors G) (neighbors (clone G i j)) diff eq same large
  exact (not_lt_of_ge score_le) strict

/-- In the extremal witness, deleting j leaves exactly one independent
rate on the neighbors of i when the two groups differ and i's group
is at least as large. The only extension input is the cofactor X and
double-V theorem. -/
theorem gain_one (ext : Comparison.XandV) (h : FirstFailure n)
    (best : Best (typeCount affineLows) (twinScore affineLows) G)
    (li : valence G i = 5) (lj : valence G j = 5) (ai : ¬ HasPivot G i)
    (aj : ¬ HasPivot G j) (diff : neighbors G i ≠ neighbors G j)
    (large : (group G j).card ≤ (group G i).card) :
    spatial n (join (without G j) (onSet (neighbors G i))) = spatial n (without G j) + 1 := by
  have pos := positive_gain h best.1 li j
  have ne : i ≠ j := fun eq => diff (congrArg (neighbors G) eq)
  by_contra bad
  exact clone_impossible h best li lj ai aj diff large
    (clone_witness ext h best.1 ne li lj ai aj (by omega))

theorem gain_one_of_mem (ext : Comparison.XandV) (h : FirstFailure n)
    (best : Best (typeCount affineLows) (twinScore affineLows) G)
    (mi : i ∈ affineLows G) (mj : j ∈ affineLows G) (diff : neighbors G i ≠ neighbors G j)
    (large : (group G j).card ≤ (group G i).card) :
    spatial n (join (without G j) (onSet (neighbors G i))) = spatial n (without G j) + 1 := by
  obtain ⟨li,ai⟩ := (low_iff _ _).mp mi
  obtain ⟨lj,aj⟩ := (low_iff _ _).mp mj
  exact gain_one ext h best li lj ai aj diff large

end Graver.Twin

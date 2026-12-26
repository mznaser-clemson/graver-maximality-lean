import Graver.FlatProof.Active

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

def mark (F : Family (Graver.Edge n)) (v : Fin n) :=
  if v ∈ active F then (if cost F v < 5 then 1 else 2) else 0

def Score (F : Family (Graver.Edge n)) : Prop :=
  (∑ i, (2 * cost F i + mark F i)) ≤ 4 * cofactor n F

def Tight (F : Family (Graver.Edge n)) : Prop :=
  (∑ i, cost F i) + (active F).card ≤ 2 * cofactor n F + 2

theorem score_of_tight (cyc : Cyclic F) (ne : ∃ e, F e) (tight : Tight F) : Score F := by
  have bound (i : Fin n) : 2 * mark F i + (if i ∈ active F then 1 else 0) ≤ cost F i := by
    by_cases mem : i ∈ active F
    · rw [mark,if_pos mem,if_pos mem]
      have := cost_min cyc mem
      split <;> omega
    simp [mark,mem]
  have h := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_add_distrib,← mul_sum] at h
  have eq : (∑ i, if i ∈ active F then 1 else 0 : ℕ) = (active F).card := by
    rw [← sum_filter]
    simp
  rw [eq] at h
  have high := rank_active cyc ne
  unfold Tight at tight
  unfold Score
  rw [sum_add_distrib,← mul_sum]
  omega

theorem score_low (cyc : Cyclic F) (ne : ∃ e, F e) (score : Score F) :
    ∃ v, 0 < valence F v ∧ cofactor n F ≤ cofactor n (without F v) + 4 := by
  by_contra! all
  have step (i : Fin n) (m : i ∈ active F) : 12 ≤ 2 * cost F i + mark F i := by
    have h := all i (positive.mp m)
    have d : ¬ cost F i < 5 := by unfold cost;omega
    rw [mark,if_pos m,if_neg d]
    omega
  have sum := sum_le_sum step
  rw [sum_const,smul_eq_mul] at sum
  have high := rank_active cyc ne
  have le := sum_le_sum_of_subset (f:=fun i => 2 * cost F i + mark F i) (subset_univ (active F))
  dsimp only at le
  unfold Score at score
  omega

theorem union_bound (F G : Family (Graver.Edge n)) :
    cofactor n (join F G) ≤ cofactor n F + cofactor n G := by
  have := (cofactor n).submod F G
  omega

theorem split_sub (h : cofactor n (join F G) = cofactor n F + cofactor n G)
    {A : Family (Graver.Edge n)} (inc : incl A F) :
    cofactor n (join A G) = cofactor n A + cofactor n G := by
  have sub : incl (join F G) (join F (join A G)) := fun _ m => m.imp id .inr
  have inside : incl A (meet F (join A G)) := fun _ m => ⟨inc _ m,.inl m⟩
  have a := (cofactor n).mono sub
  have b := (cofactor n).mono inside
  have c := (cofactor n).submod F (join A G)
  have d := union_bound A G
  omega

theorem flip (F G : Family (Graver.Edge n)) : join F G = join G F := by
  funext e
  exact propext or_comm

theorem split_cost (h : cofactor n (join F G) = cofactor n F + cofactor n G) (v : Fin n) :
    cost (join F G) v = cost F v + cost G v := by
  have left := split_sub h (show incl (without F v) F from fun _ m => m.1)
  rw [flip,add_comm] at left
  have right := split_sub left (show incl (without G v) G from fun _ m => m.1)
  have eq : without (join F G) v = join (without G v) (without F v) := by
    funext e
    apply propext
    simp only [without,join,removeVertex]
    tauto
  have a := cost_eq (join F G) v
  rw [eq,h,right] at a
  have b := cost_eq F v
  have c := cost_eq G v
  omega

theorem split_cyclic (cyc : Cyclic (join F G))
    (h : cofactor n (join F G) = cofactor n F + cofactor n G) : Cyclic F := by
  intro e he
  have le := (cofactor n).mono (incl_erase_add (join F G) e)
  rw [cyc _ (.inl he),h] at le
  have sub : incl (Spokes.erase (join F G) e) (join (Spokes.erase F e) G) :=
    fun _ m => m.1.imp (fun t => ⟨t,m.2⟩) id
  have low := ((cofactor n).mono sub).trans (union_bound _ _)
  have hi := (cofactor n).mono (show incl (add (Spokes.erase F e) e) F from
    fun _ m => m.elim And.left (fun t => t ▸ he))
  apply le_antisymm _ ((cofactor n).self_le _ _)
  omega

theorem split_score (h : cofactor n (join F G) = cofactor n F + cofactor n G)
    (f : Score F) (g : Score G) : Score (join F G) := by
  have m (i) : mark (join F G) i ≤ mark F i + mark G i := by
    simp only [mark,active_join,mem_union,split_cost h]
    by_cases a : i ∈ active F <;> by_cases b : i ∈ active G
    · simp only [a,b,or_self,if_true];split_ifs <;> omega
    · simp [a,b,zero_cost b]
    · simp [a,b,zero_cost a]
    simp [a,b]
  unfold Score at *
  have le := sum_le_sum (s:=univ) (fun i _ => m i)
  simp only [sum_add_distrib,split_cost h,mul_add,h] at *
  omega

end Graver.FlatProof

import Graver.Comparison.Cover

/-! # Vertex deletion inside a cofactor flat -/
noncomputable section
namespace Graver.Comparison
open Spokes Finset Complete Deletion Deletion.Cone Divisor
open scoped Classical
variable {n : ℕ} {F : Family (Graver.Edge n)} {v : Fin n}
  {S : Finset (Finset (Fin n))} {b c : Finset (Fin n)}

def through (F : Family (Graver.Edge n)) (v : Fin n) :=
  (bodies F univ).filter (v ∈ ·)

theorem drop_clique (big : 5 ≤ b.card) (v : Fin n) :
    nullity (cofactor n) (onSet b) + (if v ∈ b then 4 else 0) =
    nullity (cofactor n) (without (onSet b) v) + (if v ∈ b then b.card else 0) := by
  by_cases hv : v ∈ b
  · have deg : valence (onSet b) v = b.card - 1 := by
      rw [← card_neighbors,on_neighbors _ hv,card_erase_of_mem hv]
    have count := Graver.partition (onSet b) v
    have rank := null_sum (cofactor n) (onSet b)
    have rem := null_sum (cofactor n) (without (onSet b) v)
    rw [remove_on,Complete.formula (cofactor_rules n),card_erase_of_mem hv,if_neg (by omega)] at rem
    rw [Complete.formula (cofactor_rules n),if_neg (by omega)] at rank
    rw [if_pos hv,if_pos hv,remove_on]
    rw [remove_on] at count
    omega
  · rw [if_neg hv,if_neg hv,remove_on,erase_eq_of_not_mem hv]

theorem flat_drop (law : FlatFormula n) (closed : Closed F) (v : Fin n) :
    cofactor n (without F v) + valence F v + 4 * (through F v).card ≤
      cofactor n F + ∑ b ∈ through F v, b.card := by
  obtain ⟨order,defect⟩ := exact_defect law closed (cofactor_rules n)
  let C := fun b : Finset (Fin n) => without (onSet b) v
  have lower := ordered_lower (cofactor_rules n) order C (fun _ _ _ h => h.1) Subset.rfl
  have inc : incl (pieces C (bodies F univ)) (without F v) := by
    rintro e ⟨b,hb,h⟩
    exact ⟨(Cone.mem.mp hb).2.2.1 e h.1,h.2⟩
  have upper := lower.trans (null_mono _ inc)
  have sum := sum_congr (rfl : bodies F univ = bodies F univ)
    (fun b hb => drop_clique (Cone.mem.mp hb).1 v)
  have eq : nullity (cofactor n) F + 4 * (through F v).card =
      (∑ b ∈ bodies F univ, nullity (cofactor n) (C b)) + ∑ b ∈ through F v, b.card := by
    rw [defect,through,mul_comm 4,← smul_eq_mul,← sum_const,sum_filter,sum_filter,
      ← sum_add_distrib,← sum_add_distrib]
    exact sum
  have a := null_sum (cofactor n) F
  have b := null_sum (cofactor n) (without F v)
  have c := Graver.partition F v
  omega

theorem overlap_bound (closed : Closed F) (hb : b ∈ bodies F univ)
    (hc : c ∈ bodies F univ) (ne : b ≠ c) : (b ∩ c).card ≤ 2 := by
  by_contra! h
  have le (a d : Finset (Fin n)) (ma : a ∈ bodies F univ) (md : d ∈ bodies F univ)
      (cap : 3 ≤ (a ∩ d).card) : d ⊆ a := by
    intro i hi
    by_contra ho
    obtain ⟨T,sub,count⟩ := exists_subset_card_eq cap
    have ta : T ⊆ a := sub.trans inter_subset_left
    have td : insert i T ⊆ d := insert_subset hi (sub.trans inter_subset_right)
    have inc : incl (attach a i T) F := by
      rintro e (u|u)
      · exact (Cone.mem.mp ma).2.2.1 e u
      exact (Cone.mem.mp md).2.2.1 e (on_mono td _ u)
    have clique : incl (onSet (insert i a)) F := by
      intro e he
      apply closed e
      apply (cofactor n).spans_mono inc
      have sub' : incl (add (attach a i T) e) (onSet (insert i a)) := by
        rintro f ((u|u)|rfl)
        · exact on_mono (subset_insert _ _) f u
        · exact on_mono (insert_subset_insert _ ta) f u
        exact he
      apply le_antisymm _ ((cofactor n).self_le _ _)
      apply ((cofactor n).mono sub').trans
      rw [Complete.add_vertex (cofactor_rules n) ho,
        Complete.star_rank (cofactor_rules n) ho ta (by omega),count]
      omega
    have eq := (Cone.mem.mp ma).2.2.2 _ (subset_insert _ _) (subset_univ _) clique
    exact ho (eq ▸ mem_insert_self i a)
  exact ne (Subset.antisymm (le c b hc hb (by rw [inter_comm];exact h)) (le b c hb hc h))


theorem shell_count (order : BodyGraph.OrderedCover (bodies F univ)) (closed : Closed F)
    (sub : S ⊆ bodies F univ) (two : 2 ≤ S.card) :
    (∑ b ∈ S, b.card) + 6 ≤ 4 * S.card + (S.biUnion id).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨b,hb,sm⟩ := order.last sub (card_pos.mp (by omega))
    let R := S.erase b
    have cr : R.card = S.card - 1 := card_erase_of_mem hb
    have eq : S.biUnion id = b ∪ R.biUnion id := by
      conv_lhs => rw [← insert_erase hb,biUnion_insert]
      rfl
    rw [eq,← add_sum_erase _ _ hb]
    have overlap := card_union_add_card_inter b (R.biUnion id)
    by_cases h : 2 ≤ R.card
    · have step := ih R (erase_ssubset hb) ((erase_subset _ _).trans sub) h
      unfold R at *
      omega
    obtain ⟨c,hc⟩ := card_eq_one.mp (show R.card = 1 by omega)
    have mem : c ∈ S.erase b := by change c ∈ R;rw [hc];simp
    have inter := overlap_bound closed (sub hb) (sub (mem_erase.mp mem).2)
      (Ne.symm (mem_erase.mp mem).1)
    change (b.card + ∑ x ∈ R, x.card) + 6 ≤ 4 * S.card + (b ∪ R.biUnion id).card
    have un := card_union_add_card_inter b c
    simp [hc]
    omega

theorem near (hb : b ∈ through F v) : b ⊆ insert v (neighbors F v) := by
  intro i hi
  by_cases eq : i = v
  · exact mem_insert.mpr (Or.inl eq)
  obtain ⟨h,hv⟩ := mem_filter.mp hb
  have clq := (Cone.mem.mp h).2.2.1
  apply mem_insert_of_mem
  apply (One.graph_adj F v i).mpr
  rcases lt_or_gt_of_ne eq with lt|lt
  · exact ⟨Ne.symm eq,⟨(i,v),lt⟩,clq _ ⟨hi,hv⟩,.inr rfl,.inl rfl⟩
  exact ⟨Ne.symm eq,⟨(v,i),lt⟩,clq _ ⟨hv,hi⟩,.inl rfl,.inr rfl⟩

theorem multiple_drop (law : FlatFormula n) (closed : Closed F)
    (two : 2 ≤ (through F v).card) : cofactor n (without F v) + 5 ≤ cofactor n F := by
  have bound := shell_count (exact_defect law closed (cofactor_rules n)).1 closed
    (filter_subset _ _) two
  have sub : (through F v).biUnion id ⊆ insert v (neighbors F v) := by
    intro i hi
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp hi
    exact near hb h
  have c := card_le_card sub
  rw [card_insert_of_not_mem off_neighbors,card_neighbors] at c
  have := flat_drop law closed v
  unfold through at *
  omega

end Graver.Comparison

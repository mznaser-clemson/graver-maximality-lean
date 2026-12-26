import Graver.Low

/-! Count the edges induced by twins and their common neighborhood.
The bound does not require the affine interpolation argument. -/
namespace Graver.Bridge
open Spokes Finset Complete
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {U T : Finset (Fin n)}

theorem induced_twins (eq : ∀ i ∈ T, neighbors B i = U) :
    size (meet B (onSet (T ∪ U))) = U.card * T.card + size (meet B (onSet U)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert v T hv ih =>
    have here := eq v (mem_insert_self _ _)
    have off : v ∉ T ∪ U := by rw [mem_union,← here]; exact not_or.mpr ⟨hv,off_neighbors⟩
    have rest := ih (fun i hi => eq i (mem_insert_of_mem hi))
    rw [insert_union,card_insert_of_not_mem hv]
    let D := meet B (onSet (insert v (T ∪ U)))
    have del : without D v = meet B (onSet (T ∪ U)) := by
      funext e
      apply propext
      constructor
      · rintro ⟨⟨h,a,b⟩,m⟩
        exact ⟨h,(mem_insert.mp a).resolve_left (fun t => m (.inl t)),
          (mem_insert.mp b).resolve_left (fun t => m (.inr t))⟩
      · rintro ⟨h,a,b⟩
        exact ⟨⟨h,mem_insert_of_mem a,mem_insert_of_mem b⟩,fun ht =>
          off (inside (S:=T ∪ U) ⟨a,b⟩ ht)⟩
    have deg : valence D v = U.card := by
      rw [← here,card_neighbors,incidence,incidence]
      congr 1
      ext e
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · rintro ⟨he,t⟩
        have aux (a) (ha : touches e a) : a ∈ insert v (T ∪ U) := by
          by_cases av : a = v
          · exact mem_insert.mpr (.inl av)
          · apply mem_insert_of_mem
            apply mem_union.mpr
            right
            rw [← here]
            exact (One.graph_adj _ _ _).mpr ⟨Ne.symm av,e,he,t,ha⟩
        exact ⟨⟨he,aux _ (.inl rfl),aux _ (.inr rfl)⟩,t⟩
    rw [← partition D v,del,deg,rest,Nat.mul_add,Nat.mul_one]
    omega

theorem twin_budget (w : Witness B) (five : U.card = 5)
    (eq : ∀ i ∈ T, neighbors B i = U) :
    2 * T.card + size (meet B (onSet U)) ≤ 9 := by
  have h := (cofactor n).mono
    (show incl (meet B (onSet (T ∪ U))) (onSet (T ∪ U)) from fun _ a => a.2)
  rw [w.hereditary (fun _ a => a.1),induced_twins eq,Complete.formula (cofactor_rules n),
      five] at h
  have a := card_union_le T U
  have b : U.card ≤ (T ∪ U).card := card_le_card subset_union_right
  rw [if_neg (by omega)] at h
  omega

theorem twin_bound (w : Witness B) (five : U.card = 5)
    (eq : ∀ i ∈ T, neighbors B i = U) : T.card ≤ 4 := by
  have := twin_budget w five eq
  omega
end Graver.Bridge

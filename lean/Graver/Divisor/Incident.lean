import Graver.Divisor.BodyGraph

/-! # Incident excess from the rank of an induced body family -/

noncomputable section
namespace Graver.Divisor.BodyGraph
open Graver.Deletion Graver.Zero Variation
open Spokes Complete Finset
open scoped Classical

variable {n : ℕ} {F : Family (Edge n)} {S T : Finset (Finset (Fin n))} {v : Fin n}

theorem filter_incident (F : Family (Edge n)) (S : Finset (Finset (Fin n))) (v : Fin n) :
    incidentExcess (endpoints F) (S.filter (v ∈ ·)) v = incidentExcess (endpoints F) S v := by
  unfold incidentExcess
  apply sum_congr rfl
  intro a _
  split
  · rename_i h
    have ht : touches a.val v := by
      simpa [endpoints,touches,eq_comm] using h
    have eq : multiplicity (endpoints F) (S.filter (v ∈ ·)) a =
        multiplicity (endpoints F) S a := by
      unfold Variation.multiplicity
      congr 1
      ext b
      simp only [mem_filter]
      exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,inside ((mem_filter.mp p.2).2) ht⟩,p.2⟩⟩
    rw [eq]
  · rfl

theorem multiplicity_other (through : ∀ b ∈ T, v ∈ b) (a : Idx F) (ha : touches a.val v) :
    multiplicity (endpoints F) T a = Variation.degree T (other v a.val) := by
  unfold Variation.multiplicity Variation.degree
  congr 1
  ext b
  simp only [mem_filter,edges,mem_univ,true_and,endpoints,other]
  apply and_congr_right
  intro hb
  have hv := through b hb
  split
  · rename_i h
    simp [h,hv]
  · rename_i h
    simp [ha.resolve_left h,hv]

theorem incident_sum (through : ∀ b ∈ T, v ∈ b) (clique : ∀ b ∈ T, incl (onSet b) F) :
    incidentExcess (endpoints F) T v =
      ∑ i ∈ univ.erase v, (Variation.degree T i - 1) := by
  have h : incidentExcess (endpoints F) T v =
      ∑ a ∈ univ.filter (fun a : Idx F => touches a.val v),
        (multiplicity (endpoints F) T a - 1) := by
    simp only [incidentExcess,sum_filter]
    apply sum_congr rfl
    intro a _
    simp [endpoints,touches,eq_comm]
  rw [h]
  apply sum_of_injOn (fun a : Idx F => other v a.val)
  · intro a ha b hb he
    exact Subtype.ext (other_inj (mem_filter.mp ha).2 (mem_filter.mp hb).2 he)
  · intro a ha
    exact mem_erase.mpr ⟨other_ne (mem_filter.mp ha).2,mem_univ _⟩
  · intro i hi hi'
    by_cases q : 0 < Variation.degree T i
    · obtain ⟨b,hb⟩ := card_pos.mp q
      obtain ⟨hb,hib⟩ := mem_filter.mp hb
      have hv := through b hb
      exfalso
      apply hi'
      rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with lt|lt
      · let a : Edge n := ⟨(i,v),lt⟩
        refine ⟨⟨a,clique b hb a ⟨hib,hv⟩⟩,mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩,?_⟩
        exact if_neg lt.ne
      · let a : Edge n := ⟨(v,i),lt⟩
        exact ⟨⟨a,clique b hb a ⟨hv,hib⟩⟩,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,if_pos rfl⟩
    · omega
  · intro a ha
    rw [multiplicity_other through a (mem_filter.mp ha).2]

theorem vertex_count (T : Finset (Finset (Fin n))) :
    ∑ b ∈ T, b.card = (Variation.covered T).card + ∑ i, (Variation.degree T i - 1) := by
  have h : ∑ b ∈ T, b.card = ∑ i, Variation.degree T i := by
    simp only [Variation.degree,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp
  rw [h,Variation.covered,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega

theorem through_count (hn : T.Nonempty) (through : ∀ b ∈ T, v ∈ b)
    (clique : ∀ b ∈ T, incl (onSet b) F) :
    (∑ b ∈ T, b.card) + 1 =
      (Variation.covered T).card + incidentExcess (endpoints F) T v + T.card := by
  have eq : Variation.degree T v = T.card := by
    rw [Variation.degree,filter_true_of_mem through]
  rw [vertex_count,incident_sum through clique,← sum_erase_add _ _ (mem_univ v),eq]
  have := card_pos.mpr hn
  omega


theorem excess_eq (noOther : ∀ a : Idx F, 1 < multiplicity (endpoints F) T a → touches a.val v) :
    ∑ b ∈ T, (Variation.edges (endpoints F) b).card =
      (T.biUnion (Variation.edges (endpoints F))).card + incidentExcess (endpoints F) T v := by
  rw [Variation.edge_count,incidentExcess]
  congr 1
  apply sum_congr rfl
  intro a _
  split
  · rfl
  · rename_i h
    have q : ¬ touches a.val v := by simpa [endpoints,touches,eq_comm] using h
    have := mt (noOther a) q
    omega

/-- Passing from the full family on these labels to the original
selection preserves the incident bound. We use only the lower part
of the body rank formula and the strict rank upper bound, combined. -/
theorem incident (sub : S ⊆ T) (hn : S.Nonempty)
    (same : Variation.covered S = Variation.covered T)
    (through : ∀ b ∈ T, v ∈ b) (big : ∀ b ∈ T, 3 ≤ b.card)
    (clique : ∀ b ∈ T, incl (onSet b) F)
    (noOther : ∀ a : Idx F, 1 < multiplicity (endpoints F) T a → touches a.val v)
    (rank : 3 * (∑ b ∈ T, b.card) + (T.biUnion (Variation.edges (endpoints F))).card + 7 ≤
      6 * T.card + 3 * (Variation.covered T).card +
        ∑ b ∈ T, (Variation.edges (endpoints F) b).card) :
    2 * incidentExcess (endpoints F) S v + 4 ≤ 3 * S.card := by
  have full := through_count (hn.mono sub) through clique
  have sel := through_count hn (fun b hb => through b (sub hb)) (fun b hb => clique b (sub hb))
  have gap : 3 * (T \ S).card ≤ ∑ b ∈ T \ S, b.card := by
    simpa [mul_comm] using sum_le_sum (s:=T \ S) (fun b hb => big b (mem_sdiff.mp hb).1)
  have sum : (∑ b ∈ T \ S, b.card) + (∑ b ∈ S, b.card) = ∑ b ∈ T, b.card := sum_sdiff sub
  have card := card_sdiff_add_card_eq_card sub
  rw [excess_eq noOther] at rank
  rw [same] at sel
  omega

end Graver.Divisor.BodyGraph

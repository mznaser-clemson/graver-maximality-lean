import Graver.FlatProof.Coloop
import Graver.FlatProof.Bodies

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

theorem if_missing (flat : Closed F) (s : Simplicial F v)
    (bad : neighbors F v ∉ bodies (without F v) univ) : (neighbors F v).card ≤ 4 := by
  by_contra! big
  apply bad
  have on := away_clique s.2 off_neighbors
  refine Cone.mem.mpr ⟨big,subset_univ _,on,?_⟩
  intro c sub _ h
  have sz := card_le_card sub
  have off := away_box h (by omega)
  obtain ⟨U,hs,num⟩ := exists_subset_card_eq (s:=neighbors F v) (n:=3) (by omega)
  have add : incl (attach c v U) F := by
    rintro e (m|m)
    · exact (h _ m).1
    exact add_center s.2 (Subset.refl _) _ (on_mono (insert_subset_insert _ hs) _ m)
  have clq : incl (onSet (insert v c)) F := fun e m => flat _ (span_three (hs.trans sub) num off add m)
  have endp := inside_closed clq (mem_insert_self _ _)
  exact Subset.antisymm (fun i hi => (mem_insert.mp (endp (mem_insert_of_mem hi))).resolve_left
    (fun e => off (e ▸ hi))) sub

theorem append_small {T : Finset (Finset (Fin n))} (order : BodyGraph.OrderedCover T)
    (small : b ∉ T → b.card ≤ 4) : BodyGraph.OrderedCover (insert b T) := by
  by_cases hb : b ∈ T
  · rwa [insert_eq_of_mem hb]
  obtain ⟨t,inj,bound⟩ := order
  let f (a : Finset (Fin n)) := if a = b then T.sup t + 1 else t a
  have max (a) (ha : a ∈ T) : f a = t a ∧ f a < f b := by
    have ne : a ≠ b := fun e => hb (e ▸ ha)
    have h := le_sup (f:=t) ha
    have ea : f a = t a := if_neg ne
    have eb : f b = T.sup t + 1 := if_pos rfl
    exact ⟨ea,by rw [ea,eb]; exact Nat.lt_succ_of_le h⟩
  refine ⟨f,?_,?_⟩
  · intro c hc d hd e
    rcases mem_insert.mp hc with rfl|m <;> rcases mem_insert.mp hd with rfl|q
    · rfl
    · exact ((max _ q).2.ne e.symm).elim
    · exact ((max _ m).2.ne e).elim
    exact inj m q ((max _ m).1.symm.trans (e.trans (max _ q).1))
  intro a ha
  rcases mem_insert.mp ha with rfl|m
  · exact (card_le_card inter_subset_left).trans (small hb)
  apply le_trans _ (bound a m)
  apply card_le_card
  intro i hi
  obtain ⟨ia,ho⟩ := mem_inter.mp hi
  obtain ⟨c,hc,ic⟩ := mem_biUnion.mp ho
  obtain ⟨hc,lt⟩ := mem_filter.mp hc
  have cm := (mem_insert.mp hc).resolve_left (fun e => (lt.trans (max _ m).2).ne (congrArg f e))
  rw [(max _ m).1,(max _ cm).1] at lt
  exact mem_inter.mpr ⟨ia,mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨cm,lt⟩,ic⟩⟩

theorem lift_order (flat : Closed F) (s : Simplicial F v)
    (order : BodyGraph.OrderedCover (bodies (without F v) univ)) :
    BodyGraph.OrderedCover (bodies F univ) := by
  have h := append_small order (if_missing flat s)
  rw [← image_bodies s] at h
  obtain ⟨t,inj,bound⟩ := h
  refine ⟨fun b => t (b.erase v),fun b hb c hc eq =>
    inj_bodies s hb hc (inj (mem_image_of_mem _ hb) (mem_image_of_mem _ hc) eq),?_⟩
  intro b hb
  refine le_trans (card_le_card ?_) (bound _ (mem_image_of_mem _ hb))
  intro i hi
  obtain ⟨ib,ho⟩ := mem_inter.mp hi
  obtain ⟨c,hc,ic⟩ := mem_biUnion.mp ho
  obtain ⟨m,lt⟩ := mem_filter.mp hc
  have iv : i ≠ v := by
    intro e
    subst i
    exact lt.ne (congrArg (fun b => t (b.erase v))
      ((unique_box s m ic).trans (unique_box s hb ib).symm))
  exact mem_inter.mpr ⟨mem_erase.mpr ⟨iv,ib⟩,mem_biUnion.mpr ⟨c.erase v,
    mem_filter.mpr ⟨mem_image_of_mem _ m,lt⟩,mem_erase.mpr ⟨iv,ic⟩⟩⟩

end Graver.FlatProof

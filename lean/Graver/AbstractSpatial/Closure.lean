import Graver.Abstract.Axioms
import Graver.Low

/-! Closure support and rigidity gluing using zero-extension and the
complete-graph ranks. -/
noncomputable section
namespace Graver.Abstract
open Spokes Complete Finset
open scoped Classical
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n} {e : Graver.Edge n}
    {r : Spokes.Rank (Graver.Edge n)}

theorem new_edge_degree (rules : LowRules r touches (listing n))
    (span : r.spans F e) (miss : ¬ F e) (m : touches e v) :
    3 ≤ valence F v := by
  have old : without (add F e) v = without F v := by
    funext f
    apply propext
    exact ⟨fun h => ⟨h.1.resolve_right (fun eq => h.2 (eq.symm ▸ m)),h.2⟩,
      fun h => ⟨.inl h.1,h.2⟩⟩
  have count := Graver.partition (add F e) v
  rw [old,grows miss] at count
  have orig := Graver.partition F v
  have upper := extend_size r (without F v) (B:=F) (fun _ h => h.1)
  by_contra! small
  have low : valence (add F e) v ≤ 3 := by omega
  have eq : r (add F e) = r (without (add F e) v) + valence (add F e) v :=
    rules.zeroExtension _ _ low
  rw [old] at eq
  unfold Spokes.Rank.spans at span
  omega

theorem span_support (rules : LowRules r touches (listing n)) :
    incl (r.spans F) (onSet (vertices F)) := by
  intro e h
  by_cases m : F e
  · exact endpoints e m
  have used (i) (t : touches e i) : i ∈ vertices F := by
    have d := new_edge_degree rules h m t
    rw [incidence] at d
    obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (univ.filter fun f => F f ∧ touches f i).card by omega)
    exact mem_vertices.mpr ⟨f,(mem_filter.mp hf).2⟩
  exact ⟨used _ (.inl rfl),used _ (.inr rfl)⟩

theorem span_large (rules : LowRules r touches (listing n))
    (span : r.spans F e) (miss : ¬ F e) : 4 ≤ n := by
  have deg := new_edge_degree rules span miss (show touches e e.val.1 from .inl rfl)
  have bound := card_le_univ (insert e.val.1 (neighbors F e.val.1))
  rw [card_insert_of_not_mem off_neighbors,card_neighbors,Fintype.card_fin] at bound
  omega

theorem span_subst (r : Spokes.Rank (Graver.Edge n)) (sub : incl G (r.spans F))
    (hit : r.spans G e) : r.spans F e := by
  have eq := r.join_spanned (listing n) (by simp [listing]) sub
  have h := r.spans_mono (show incl G (join F G) from fun _ m => .inr m) hit
  apply le_antisymm _ (r.self_le _ _)
  rw [← eq,← h]
  exact r.mono (fun _ m => m.imp Or.inl id)

theorem glue_piece (rules : LowRules r touches (listing n))
    {S T : Finset (Fin n)} (big : 3 ≤ (S ∩ T).card)
    (left : incl (onSet S) (r.spans F)) (right : incl (onSet T) (r.spans F))
    (x : Fin n) (xt : x ∈ T) : incl (onSet (insert x S)) (r.spans F) := by
  by_cases mem : x ∈ S
  · rw [insert_eq_of_mem mem]
    exact left
  obtain ⟨W,sub,cnt⟩ := exists_subset_card_eq big
  have ws : W ⊆ S := sub.trans inter_subset_left
  have wt : insert x W ⊆ T := insert_subset xt (sub.trans inter_subset_right)
  have cap := star_rank rules mem ws (by omega)
  have lower := add_vertex rules mem
  have le := card_le_card ws
  have eq : r (attach S x W) = r (onSet (insert x S)) := by omega
  have inc : incl (attach S x W) (r.spans F) := by
    rintro e (m|m)
    · exact left _ m
    exact right _ ⟨wt m.1,wt m.2⟩
  intro e h
  apply span_subst r inc
  apply le_antisymm _ (r.self_le _ _)
  rw [eq]
  apply r.mono
  rintro f ((m|m)|rfl)
  · exact ⟨mem_insert_of_mem m.1,mem_insert_of_mem m.2⟩
  · exact ⟨insert_subset_insert _ ws m.1,insert_subset_insert _ ws m.2⟩
  exact h

theorem glue (rules : LowRules r touches (listing n)) (F G : Family (Graver.Edge n))
    (hF : r.spans F = onSet (vertices F)) (hG : r.spans G = onSet (vertices G))
    (big : 3 ≤ (vertices F ∩ vertices G).card) :
    r.spans (join F G) = onSet (vertices (join F G)) := by
  funext e
  apply propext
  refine ⟨span_support rules _,?_⟩
  rw [vertices_join]
  intro m
  have l : incl (onSet (vertices F)) (r.spans (join F G)) := by
    rw [← hF]
    exact fun _ h => r.spans_mono (fun _ v => .inl v) h
  have t : incl (onSet (vertices G)) (r.spans (join F G)) := by
    rw [← hG]
    exact fun _ h => r.spans_mono (fun _ v => .inr v) h
  rcases mem_union.mp m.1 with a|a <;> rcases mem_union.mp m.2 with b|b
  · exact l _ ⟨a,b⟩
  · exact glue_piece rules big l t _ b _ ⟨mem_insert_of_mem a,mem_insert_self _ _⟩
  · exact glue_piece rules big l t _ a _ ⟨mem_insert_self _ _,mem_insert_of_mem b⟩
  exact t _ ⟨a,b⟩

end Graver.Abstract

import Graver.Abstract.Axioms
import Graver.Mover.Patch
import Graver.Comparison.Cover
noncomputable section
namespace Graver.Abstract
open Spokes Complete Finset Comparison
open scoped Classical
variable {n : ℕ} {r : Spokes.Rank (Graver.Edge n)}
    {S T : Finset (Fin n)} {v : Fin n}
set_option maxHeartbeats 750000

theorem sub_vertices (S : Finset (Fin n)) : vertices (onSet S) ⊆ S := by
  intro v hv
  obtain ⟨_,m,t⟩ := mem_vertices.mp hv
  exact inside m t

theorem all_vertices (size : 2 ≤ S.card) : vertices (onSet S) = S := by
  apply Subset.antisymm (sub_vertices S)
  intro i hi
  obtain ⟨j,mem⟩ := card_pos.mp (show 0 < (S.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨ne,hj⟩ := mem_erase.mp mem
  obtain ⟨e,a,b⟩ := Mover.edge_pair ne.symm
  exact mem_vertices.mpr ⟨e,Mover.endpoints (p:=fun k => k ∈ S) ne.symm a b hi hj,a⟩

theorem closed_clique (h : Axioms r) (S : Finset (Fin n)) :
    r.spans (onSet S) = onSet (vertices (onSet S)) := by
  funext e
  apply propext
  constructor
  · intro m
    have nil : vertices (nullSet : Family (Graver.Edge n)) = ∅ := by
      ext; simp [mem_vertices,nullSet]
    have incl0 := h.a1 (onSet S) nullSet (by simp [nil])
    have g := incl0 e (r.spans_mono (fun _ x => .inl x) m)
    rw [nil] at g
    exact g.resolve_right (by simp [onSet])
  exact fun t => r.spans_of_mem ⟨sub_vertices S t.1,sub_vertices S t.2⟩

theorem add_small (h : Axioms r) (off : v ∉ S) (sub : T ⊆ S) (size : T.card ≤ 3) :
    r (attach S v T) = r (onSet S) + T.card := by
  have base : without (attach S v T) v = onSet S := old off sub
  have count := Graver.partition (attach S v T) v
  rw [degree_attach off sub,base] at count
  have le := extend_size r (onSet S) (B:=attach S v T) (fun _ m => .inl m)
  apply le_antisymm (by omega)
  clear count base le
  induction T using Finset.induction_on with
  | empty =>
    rw [card_empty,add_zero]
    exact r.mono (fun _ m => .inl m)
  | @insert x T hx ih =>
    obtain ⟨xs,ts⟩ := insert_subset_iff.mp sub
    rw [card_insert_of_not_mem hx] at size ⊢
    have sm : (vertices (onSet S) ∩ vertices (onSet (insert v T))).card ≤ 2 := by
      refine (card_le_card (t:=T) ?_).trans (by omega)
      intro i mi
      obtain ⟨a,b⟩ := mem_inter.mp mi
      exact (mem_insert.mp (sub_vertices _ b)).resolve_left
        (fun eq => off (eq ▸ sub_vertices S a))
    obtain ⟨e,tv,tx⟩ := Mover.edge_pair (show v ≠ x from fun eq => off (eq.symm ▸ xs))
    have miss : ¬ r.spans (attach S v T) e := by
      intro yes
      rcases h.a1 _ _ sm e yes with a|a
      · exact off (sub_vertices S (inside a tv))
      exact hx ((mem_insert.mp (sub_vertices _ (inside a tx))).resolve_left
        (fun eq => off (eq ▸ xs)))
    have inc : incl (add (attach S v T) e) (attach S v (insert x T)) := by
      rintro f (m|rfl)
      · exact attach_mono S v (subset_insert x T) _ m
      exact .inr (Mover.endpoints (p:=fun i => i ∈ insert v (insert x T))
        (fun eq : v = x => off (eq.symm ▸ xs)) tv tx (by simp) (by simp))
    have low := r.mono (show incl (attach S v T) (add (attach S v T) e) from fun _ m => .inl m)
    have hi := r.mono inc
    have rec := ih ts (by omega)
    unfold Spokes.Rank.spans at miss
    omega

end Graver.Abstract

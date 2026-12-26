import Graver.Abstract.Rank
noncomputable section
namespace Graver.Abstract
open Spokes Complete Finset Comparison
open scoped Classical
variable {n : ℕ} {r : Spokes.Rank (Graver.Edge n)}
    {S T : Finset (Fin n)} {v : Fin n}
set_option maxHeartbeats 750000

theorem step (h : Axioms r) (off : v ∉ S) :
    r (onSet (insert v S)) = r (onSet S) + min S.card 3 := by
  by_cases sm : S.card ≤ 3
  · have eq : onSet (insert v S) = attach S v S := by
      funext e
      simp only [Complete.attach,join,onSet,mem_insert]
      apply propext
      tauto
    rw [eq,add_small h off Subset.rfl sm,min_eq_left sm]
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (s:=S) (n:=3) (by omega)
  have inS : vertices (onSet S) = S := all_vertices (by omega)
  have inT : vertices (onSet (insert v T)) = insert v T :=
    all_vertices (by rw [card_insert_of_not_mem (show v ∉ T from fun m => off (sub m)),card]; decide)
  have shared : 3 ≤ (vertices (onSet S) ∩ vertices (onSet (insert v T))).card := by
    rw [inS,inT,← card]
    exact card_le_card (subset_inter sub (subset_insert v T))
  have cover := h.a2 _ _ (closed_clique h _) (closed_clique h _) shared
  have union : S ∪ insert v T = insert v S := by
    rw [union_insert,union_eq_left.mpr sub]
  rw [vertices_join,inS,inT,union] at cover
  have sp : ∀ e, onSet (insert v S) e → r.spans (attach S v T) e := by
    intro e he
    exact (show r.spans (attach S v T) = onSet (insert v S) from cover).symm ▸ he
  have upper := r.join_spanned (listing n) (by simp [listing]) sp
  have high := r.mono (show incl (onSet (insert v S))
    (join (attach S v T) (onSet (insert v S))) from fun _ m => .inr m)
  have low := r.mono (show incl (attach S v T) (onSet (insert v S)) by
    rintro e (x|x)
    · exact ⟨mem_insert_of_mem x.1,mem_insert_of_mem x.2⟩
    exact ⟨insert_subset_insert v sub x.1,insert_subset_insert v sub x.2⟩)
  have := add_small h off sub card.le
  omega

theorem clique (h : Axioms r) (S : Finset (Fin n)) :
    r (onSet S) = cofactor n (onSet S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show onSet (∅ : Finset (Fin n)) = nullSet by funext e; simp [onSet,nullSet],
      r.zero,(cofactor n).zero]
  | @insert v S off ih => rw [step h off,add_vertex (cofactor_rules n) off,ih]

end Graver.Abstract

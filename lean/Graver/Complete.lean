import Graver.Graph
namespace Graver.Complete
open Graver Spokes Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {v : Fin n} {S T : Finset (Fin n)}
def onSet (S : Finset (Fin n)) : Family (Edge n) :=
  fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S

def attach (S : Finset (Fin n)) (v : Fin n) (T : Finset (Fin n)) :=
  join (onSet S) (onSet (insert v T))

theorem attach_mono (S : Finset (Fin n)) (v : Fin n) {U : Finset (Fin n)} (h : T ⊆ U) :
    incl (attach S v T) (attach S v U) := by
  have h' := insert_subset_insert v h
  rintro e (he|⟨ha,hb⟩)
  · exact Or.inl he
  · exact Or.inr ⟨h' ha,h' hb⟩

theorem inside {e : Edge n} {w : Fin n} (h : onSet S e) (hw : touches e w) : w ∈ S :=
  hw.elim (fun eq => eq ▸ h.1) (fun eq => eq ▸ h.2)

theorem old (hv : v ∉ S) (ht : T ⊆ S) :
    removeVertex touches (attach S v T) v = onSet S := by
  funext e
  apply propext
  constructor
  · rintro ⟨p,q⟩
    rcases p with h|h
    · exact h
    · exact ⟨ht ((mem_insert.mp h.1).resolve_left (fun e => q (.inl e))),
        ht ((mem_insert.mp h.2).resolve_left (fun e => q (.inr e)))⟩
  · exact fun h => ⟨.inl h,fun hm => hv (inside h hm)⟩

theorem degree_attach (hv : v ∉ S) (ht : T ⊆ S) :
    valence (attach S v T) v = T.card := by
  rw [← degreeOf, ← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_neighborFinset, graphOf, fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e,he,eq⟩, hne⟩
    have ev : touches e v := by
      rcases Sym2.eq_iff.mp eq with h | h
      · exact .inl h.1
      · exact .inr h.2
    have ew : touches e w := by
      rcases Sym2.eq_iff.mp eq with h | h
      · exact .inr h.2
      · exact .inl h.1
    change attach S v T e at he
    rcases he with h|h
    · exact (hv (inside h ev)).elim
    · exact (mem_insert.mp (inside h ew)).resolve_left hne.symm
  · intro hw
    have ne : v ≠ w := fun eq => hv (eq.symm ▸ ht hw)
    refine ⟨?_,ne⟩
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨⟨(v,w),h⟩, Or.inr ⟨mem_insert_self _ _,mem_insert_of_mem hw⟩,rfl⟩
    · exact ⟨⟨(w,v),h⟩, Or.inr ⟨mem_insert_of_mem hw,mem_insert_self _ _⟩,Sym2.eq_swap⟩

variable {r : Spokes.Rank (Edge n)} (rules : LowRules r touches (listing n))
include rules

theorem star_rank (hv : v ∉ S) (ht : T ⊆ S) (hc : T.card ≤ 4) :
    r (attach S v T) = r (onSet S) + min T.card 3 := by
  have deg := degree_attach hv ht
  unfold valence at deg
  rw [← old hv ht]
  by_cases h : T.card ≤ 3
  · rw [rules.zeroExtension _ v (by omega),deg,min_eq_left h]
  · have four : T.card = 4 := by omega
    rw [four] at deg ⊢
    apply rules.four_closed (Finset.nodup_toList _) (by simp [listing]) deg
    intro e he
    apply r.spans_of_mem
    rw [old hv ht]
    have near (w) (hw : touches e w) : w ∈ S := by
      obtain ⟨hne,f,hf,_,hw'⟩ := he.2 w hw
      rcases hf with h|h
      · exact inside h hw'
      · exact ht ((mem_insert.mp (inside h hw')).resolve_left hne.symm)
    exact ⟨near _ (.inl rfl),near _ (.inr rfl)⟩

theorem add_vertex (hv : v ∉ S) :
    r (onSet (insert v S)) = r (onSet S) + min S.card 3 := by
  have total : onSet (insert v S) = attach S v S := by
    funext e
    simp only [attach,join,onSet,mem_insert]
    apply propext
    tauto
  rw [total]
  by_cases h : S.card ≤ 4
  · exact star_rank rules hv (Subset.refl _) h
  obtain ⟨U,hu,cu⟩ := exists_subset_card_eq (s:=S) (n:=3) (by omega)
  have small := star_rank rules hv hu (by omega)
  rw [cu,show min 3 3 = 3 from rfl] at small
  have covered : ∀ e, attach S v S e → r.spans (attach S v U) e := by
    intro e he
    by_cases mem : onSet S e
    · exact r.spans_of_mem (Or.inl mem)
    have ends := Or.resolve_left he mem
    simp only [onSet,mem_insert] at ends
    have aux (w) (hw : w ∈ S) (inclE : attach S v (insert w U) e) :
        r.spans (attach S v U) e := by
      have cap := Finset.card_insert_le w U
      have big := star_rank rules hv (insert_subset hw hu) (by omega)
      apply Nat.le_antisymm _ (r.self_le _ _)
      have sub : incl (add (attach S v U) e) (attach S v (insert w U)) := by
        rintro i (hi|rfl)
        · exact attach_mono S v (subset_insert w U) _ hi
        · exact inclE
      have := r.mono sub
      omega
    rcases ends with ⟨ha|ha,hb|hb⟩
    · exact (e.property.ne (ha.trans hb.symm)).elim
    · exact aux _ hb (.inr ⟨mem_insert.mpr (.inl ha),mem_insert_of_mem (mem_insert_self _ _)⟩)
    · exact aux _ ha (.inr ⟨mem_insert_of_mem (mem_insert_self _ _),mem_insert.mpr (.inl hb)⟩)
    · exact (mem ⟨ha,hb⟩).elim
  have all := r.join_spanned (listing n) (by simp [listing]) covered
  have lower := r.mono (attach_mono S v hu)
  have upper := r.mono (show incl (attach S v S) (join (attach S v U) (attach S v S))
    from fun _ h => .inr h)
  omega

theorem formula (S : Finset (Fin n)) :
    r (onSet S) = 3 * S.card - 6 + (if S.card = 2 then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show onSet (∅ : Finset (Fin n)) = nullSet by funext e; simp [onSet,nullSet], r.zero]
    simp
  | @insert v S hv ih =>
    rw [add_vertex rules hv,card_insert_of_not_mem hv,ih]
    split_ifs <;> omega

theorem full (hn : 3 ≤ n) : r (allEdges (Edge n)) + 6 = 3 * n := by
  have h := formula rules univ
  rw [show onSet (univ : Finset (Fin n)) = allEdges (Edge n) by
    funext e; simp [onSet,allEdges],card_univ,Fintype.card_fin] at h
  split_ifs at h <;> omega
end Graver.Complete


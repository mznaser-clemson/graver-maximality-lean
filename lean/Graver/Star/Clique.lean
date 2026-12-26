import Graver.Star.Spec
import Graver.Comparison.Table

/-! # An extra dependent spoke at an independent star -/
noncomputable section
namespace Graver.Star
open Spokes Complete Finset Bridge Distribution Comparison
open scoped Classical
set_option maxHeartbeats 600000
variable {n : ℕ} {A : Family (Graver.Edge n)} {k z a : Fin n} {e : Graver.Edge n}

theorem neighbor_add (kz : k ≠ z) (tk : touches e k) (tz : touches e z) :
    neighbors (add A e) k = insert z (neighbors A k) := by
  ext i
  rw [mem_insert,neighbors,neighbors,One.graph_adj,One.graph_adj]
  constructor
  · rintro ⟨ki,f,hf|rfl,s,t⟩
    · exact .inr ⟨ki,f,hf,s,t⟩
    left
    unfold touches at *
    omega
  rintro (rfl|⟨ki,f,hf,s,t⟩)
  · exact ⟨kz,e,.inr rfl,tk,tz⟩
  exact ⟨ki,f,.inl hf,s,t⟩

theorem without_add (tk : touches e k) : without (add A e) k = without A k := by
  funext f
  exact propext ⟨fun m => ⟨m.1.resolve_right (fun t => m.2 (t ▸ tk)),m.2⟩,
    fun m => ⟨.inl m.1,m.2⟩⟩

theorem off_add (off : ¬ touches e k) : neighbors (add A e) k = neighbors A k := by
  apply Subset.antisymm
  · intro i hi
    obtain ⟨ki,f,hf,t,u⟩ := (One.graph_adj _ _ _).mp hi
    exact (One.graph_adj _ _ _).mpr ⟨ki,f,hf.resolve_right (fun q => off (q ▸ t)),t,u⟩
  exact restrict_neighbors (fun _ h => .inl h) _

theorem away_add (off : ¬ touches e k) : without (add A e) k = add (without A k) e := by
  funext f
  apply propext
  constructor
  · rintro ⟨h|rfl,t⟩
    · exact .inl ⟨h,t⟩
    exact .inr rfl
  rintro (h|rfl)
  · exact ⟨.inl h.1,h.2⟩
  exact ⟨.inr rfl,off⟩

theorem five_clique (ext : XandV) (h : FirstFailure n)
    (off : incl A (oldPairs a)) (five : valence A k = 5)
    (small : spatial n A < spatial n (without A k) + 5) :
    (∀ f, onSet (neighbors A k) f → (spatial n).spans A f) ∨
      ∃ T ⊆ neighbors A k, T.card = 4 ∧
        ∀ f, onSet T f → (spatial n).spans (without A k) f := by
  have outside : a ∉ neighbors A k := by
    intro ha
    obtain ⟨_,f,hf,_,ta⟩ := (One.graph_adj _ _ _).mp ha
    exact away.mp (off f hf) ta
  have agree := h.isolated A a (fun _ m => away.mp (off _ m))
  rw [agree,h.isolated (without A k) a (fun _ m => away.mp (off _ m.1))] at small
  have lift (f) (hf : onSet (neighbors A k) f) (sp : (cofactor n).spans A f) :
      (spatial n).spans A f := by
    unfold Spokes.Rank.spans
    rw [agree,h.isolated _ a]
    · exact sp
    rintro g (hg|rfl)
    · exact away.mp (off _ hg)
    exact fun t => outside (inside hf t)
  by_cases two : cofactor n (without A k) + 2 ≤ cofactor n (filled A k)
  · right
    by_contra! none
    have eq := five_gain ext five two (by
      intro T sub card
      obtain ⟨f,hf,nz⟩ := none T sub card
      refine ⟨f,hf,fun sp => nz ?_⟩
      unfold Spokes.Rank.spans
      rw [h.isolated (without A k) a (fun _ m => away.mp (off _ m.1)),h.isolated _ a]
      · exact sp
      rintro g (hg|rfl)
      · exact away.mp (off _ hg.1)
      exact fun t => outside (sub (inside hf t)))
    omega
  exact .inl fun f hf => lift f hf (small_gain_span ext five (by omega) f hf)

theorem extra_spoke (ext : XandV) (h : FirstFailure n) (kz : k ≠ z)
    (tk : touches e k) (tz : touches e z) (off : incl (add A e) (oldPairs a))
    (nz : z ∉ neighbors A k) (small : valence A k ≤ 4)
    (free : spatial n A = spatial n (without A k) + valence A k)
    (span : (spatial n).spans A e) :
    ∃ T ⊆ neighbors A k, 3 ≤ T.card ∧
      ∀ f, onSet (insert z T) f → (spatial n).spans A f := by
  have nb := neighbor_add (A:=A) kz tk tz
  have d : valence (add A e) k = valence A k + 1 := by
    rw [← card_neighbors,nb,card_insert_of_not_mem nz,card_neighbors]
  have stay := without_add (A:=A) tk
  have eq : spatial n (add A e) = spatial n (without A k) + valence A k := span.trans free
  have big : 3 ≤ valence A k := by
    by_contra! lt
    have r := Distribution.restore (show valence (add A e) k ≤ 3 by omega)
    rw [stay,d] at r
    omega
  rcases (show valence A k = 3 ∨ valence A k = 4 by omega) with three|four
  · refine ⟨neighbors A k,Subset.rfl,by rw [card_neighbors,three],?_⟩
    intro f hf
    rw [← nb] at hf
    apply (spatial n).spans_mono (show incl (without A k) A from fun _ m => m.1)
    by_contra miss
    rw [← stay] at miss
    have near : neighborsClique touches (add A e) k f := by
      exact ⟨fun t => off_neighbors (inside hf t),fun i t => (One.graph_adj _ _ _).mp (inside hf t)⟩
    have r : spatial n (add A e) = spatial n (without (add A e) k) + 4 :=
      (spatial_rules n).oneExtension _ _ (show valence (add A e) k = 4 by omega) _ near miss
    rw [stay] at r
    omega
  rcases five_clique ext h off (show valence (add A e) k = 5 by omega)
      (by rw [stay]; omega) with all|⟨T,sub,card,old⟩
  · refine ⟨neighbors A k,Subset.rfl,by rw [card_neighbors];omega,?_⟩
    intro f hf
    rw [← nb] at hf
    have sp := all f hf
    have le := (spatial n).mono (show incl (add A f) (add (add A e) f) from fun _ m => m.imp .inl id)
    exact le_antisymm (le.trans_eq (sp.trans span)) ((spatial n).self_le _ _)
  rw [stay] at old
  rw [nb] at sub
  have mem : z ∈ T := by
    by_contra absent
    have upto : T ⊆ neighbors A k :=
      fun _ m => (mem_insert.mp (sub m)).resolve_left (fun t => absent (t ▸ m))
    have same := eq_of_subset_of_card_le upto (by rw [card,card_neighbors,four])
    rw [same] at old
    have rigid : priorRigid (spatial n) touches A k := by
      intro f hf
      have near (i) (t : touches f i) := (One.graph_adj A k i).mpr (hf.2 i t)
      exact old f ⟨near _ (.inl rfl),near _ (.inr rfl)⟩
    have cap : spatial n A = spatial n (without A k) + 3 :=
      (spatial_rules n).four_closed (nodup_toList _) (by simp [listing]) four rigid
    omega
  refine ⟨T.erase z,fun _ m => (mem_insert.mp (sub (mem_erase.mp m).2)).resolve_left
    (mem_erase.mp m).1,by rw [card_erase_of_mem mem,card],?_⟩
  rw [insert_erase mem]
  exact fun f hf => (spatial n).spans_mono (fun _ m => m.1) (old f hf)

end Graver.Star

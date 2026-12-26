import Graver.Twin.Interpolation
import Graver.Comparison.Fan

/-! If the other neighborhood gains at least two, replace the deleted
center by a twin. The scalar test vanishes on every old motion, so the
new graph is dependent in the spatial matrix. -/

noncomputable section
namespace Graver.Twin
open Spokes Complete Generic Bridge Spatial Stack Module Submodule Finset
open scoped Classical

variable {n : ℕ} {G D : Family (Edge n)} {i j : Fin n}

/-- Remove the old spokes of j and give it the same neighbors as i. -/
def clone (G : Family (Edge n)) (i j : Fin n) : Family (Edge n) :=
  fun e => without G j e ∨ touches e j ∧ ∃ a ∈ neighbors G i, touches e a

theorem clone_delete (G : Family (Edge n)) (i j : Fin n) :
    without (clone G i j) j = without G j := by
  funext e
  exact propext ⟨fun h => h.1.resolve_right (fun he => h.2 he.1),fun h => ⟨.inl h,h.2⟩⟩

theorem clone_neighbors (off : j ∉ neighbors G i) :
    neighbors (clone G i j) j = neighbors G i := by
  ext a
  rw [neighbors,One.graph_adj]
  constructor
  · rintro ⟨ne,e,h,hj,ha⟩
    obtain ⟨_,b,hb,tb⟩ := h.resolve_left (fun m => m.2 hj)
    have jb : j ≠ b := fun eq => off (eq.symm ▸ hb)
    have eq : a = b := by unfold touches at *; omega
    exact eq.symm ▸ hb
  · intro ha
    have ne : j ≠ a := fun eq => off (eq.symm ▸ ha)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨ne,⟨(j,a),lt⟩,.inr ⟨.inl rfl,a,ha,.inr rfl⟩,.inl rfl,.inr rfl⟩
    · exact ⟨ne,⟨(a,j),gt⟩,.inr ⟨.inr rfl,a,ha,.inl rfl⟩,.inr rfl,.inl rfl⟩

theorem dependent_of_fit (low : valence D j = 5)
    (all : ∀ u ∈ velocities (without D j), Fits D j u) : spatial n D < size D := by
  by_contra! ge
  have free := (rank_bound (spatial n) D).antisymm ge
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨p,_,_,hp,_,_⟩ := Generic.data low
    obtain ⟨u,hu,nz⟩ := free_test_nonzero p hp rfl free
    apply nz
    rw [test,LinearMap.comp_apply,(fit_iff p hp _).mp (all u hu),map_zero]

theorem witness_of_dependent (h : FirstFailure n) (free : cofactor n D = size D)
    (full : cofactor n D = cofactor n (allEdges (Edge n))) (stress : spatial n D < size D) :
    Witness D := by
  rw [← free] at stress
  refine ⟨free,full,stress,?_,?_⟩
  · intro v
    by_contra! hv
    exact stress.ne (h.small D v (by omega))
  intro S low
  by_cases hn : ∃ v, S v
  · obtain ⟨v,hv⟩ := hn
    refine deleteLows _ _ D touches (listing n) (by simp [listing]) S low
      (fun A => ?_) stress h.small ?_
    · rw [full]
      exact (cofactor n).mono (fun _ _ => trivial)
    · intro A hA
      apply h.small A v
      have no : (fun e => A e ∧ touches e v) = nullSet := by
        funext e
        exact propext ⟨fun m => (hA e m.1 v hv m.2).elim,fun m => False.elim m⟩
      unfold valence Spokes.degree
      rw [no]
      simp [Spokes.count,nullSet]
  · have eq : meet D (retained touches S) = D := by
      funext e
      exact propext ⟨And.left,fun he => ⟨he,fun v hv => (hn ⟨v,hv⟩).elim⟩⟩
    rw [eq]
    exact fun _ _ => Iff.rfl

theorem moves_four (h : FirstFailure n) (w : Witness G) (li : valence G i = 5)
    (T : Finset (Fin n)) (sub : T ⊆ neighbors G i) (four : T.card = 4) :
    ∃ e, onSet T e ∧ ¬ (spatial n).spans (without G j) e := by
  obtain ⟨e,he,miss⟩ := no_four h w sub four
  have hp : onSet (neighbors G i) e := ⟨sub he.1,sub he.2⟩
  refine ⟨e,he,fun bad => miss ((retained_one w li (pair_old hp)).mp ?_)⟩
  exact (spatial n).spans_mono (fun _ x => x.1) bad

theorem old_eq (h : FirstFailure n) (off : j ∉ neighbors G i) :
    spatial n (join (without G j) (onSet (neighbors G i))) =
      cofactor n (join (without G j) (onSet (neighbors G i))) := by
  apply h.isolated _ j
  rintro _ (m|m)
  · exact m.2
  · exact fun t => off (inside m t)

theorem old_spans (h : FirstFailure n) {e : Edge n} (off : ¬ touches e j) :
    (spatial n).spans (without G j) e ↔ (cofactor n).spans (without G j) e := by
  unfold Spokes.Rank.spans
  have iso : ∀ a, Spokes.add (without G j) e a → ¬ touches a j := by
    rintro _ (m|rfl)
    · exact m.2
    · exact off
  rw [h.isolated _ j iso,h.isolated _ j (fun _ m => m.2)]

theorem positive_gain (h : FirstFailure n) (w : Witness G) (li : valence G i = 5)
    (j : Fin n) :
    spatial n (without G j) < spatial n (join (without G j) (onSet (neighbors G i))) := by
  have pos : 0 < (neighbors G i).card := by rw [card_neighbors,li]; decide
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨e,he,miss⟩ := moves_four (j:=j) h w li _ (erase_subset a (neighbors G i))
    (by rw [card_erase_of_mem ha,card_neighbors,li])
  have sub : incl (Spokes.add (without G j) e) (join (without G j) (onSet (neighbors G i))) := by
    rintro _ (old|rfl)
    · exact .inl old
    · exact .inr ⟨(mem_erase.mp he.1).2,(mem_erase.mp he.2).2⟩
  exact lt_of_lt_of_le (((spatial n).self_le _ _).lt_of_ne (Ne.symm miss)) ((spatial n).mono sub)

theorem clone_witness (ext : Comparison.XandV) (h : FirstFailure n) (w : Witness G)
    (ij : i ≠ j) (li : valence G i = 5) (lj : valence G j = 5)
    (ai : ¬ HasPivot G i) (aj : ¬ HasPivot G j)
    (gain : spatial n (without G j) + 2 ≤ spatial n (join (without G j) (onSet (neighbors G i)))) :
    Witness (clone G i j) := by
  have off := not_neighbor h w li lj ai
  have eq := clone_neighbors off
  have degree : valence (clone G i j) j = 5 := by rw [← card_neighbors,eq,card_neighbors,li]
  have count : cofactor n (clone G i j) = cofactor n (without G j) + 5 := by
    rw [← clone_delete G i j]
    refine Comparison.five_gain ext degree ?_ ?_
    · rw [filled,clone_delete,eq,← old_eq h off,← h.isolated _ j (fun _ m => m.2)]
      exact gain
    · rw [eq,clone_delete]
      intro T sub card
      obtain ⟨e,he,miss⟩ := moves_four (j:=j) h w li T sub card
      exact ⟨e,he,fun bad => miss ((old_spans h (fun t => off (sub (inside he t)))).mpr bad)⟩
  have old := w.hereditary (A:=without G j) (fun _ m => m.1)
  have s := partition (clone G i j) j
  rw [clone_delete,degree] at s
  have prev := partition G j
  have fit : ∀ u ∈ velocities (without (clone G i j) j), Fits (clone G i j) j u := by
    rw [clone_delete]
    intro u hu
    obtain ⟨T,t⟩ := twin_interpolation h w ij li lj ai aj u hu
    exact ⟨T,fun b => t ⟨b.val,eq ▸ b.property⟩⟩
  apply witness_of_dependent h _ _ (dependent_of_fit degree fit)
  · omega
  · rw [← w.full,w.free]
    omega

end Graver.Twin

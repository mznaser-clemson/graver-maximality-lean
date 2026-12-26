import Graver.Mover.Affine

/-! # The first deletion and the two remaining single-pivot cases -/
noncomputable section
namespace Graver.Mover
open Isolated Spokes Complete Module Submodule Bridge Finset
open scoped Classical

variable {n : ℕ} {B : Family (Edge n)} {i : Fin n}

def W (B : Family (Edge n)) (i : Fin n) :=
  fun e => oldPairs i e ∧ (spatial n).spans (without B i) e

def anchors (k l : Label B i) := ((neighbors B i).erase k.val).erase l.val

theorem old_W : incl (W B i) (oldPairs i) := fun _ h => h.1

theorem bars_W (B : Family (Edge n)) (i : Fin n) : bars (W B i) = bars (without B i) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    exact (Isolated.spans_iff _ _ _).mp he.2
  · exact rows_mono _ fun _ h => ⟨away.mpr h.2,(spatial n).spans_of_mem h⟩

theorem rank_W (B : Family (Edge n)) (i : Fin n) :
    spatial n (W B i) = spatial n (without B i) :=
  congrArg (fun U : Submodule (FieldAt n) (Loads n) => finrank (FieldAt n) U) (bars_W B i)

theorem loss_le_degree (k : Label B i) :
    spatial n (W B i) + 1 ≤ spatial n (without (W B i) k.val) + valence B k.val := by
  have h : incl (without (without B i) k.val) (without (W B i) k.val) :=
    fun _ a => ⟨⟨away.mpr a.1.2,(spatial n).spans_of_mem a.1⟩,a.2⟩
  have ne : i ≠ k.val := (One.graph_adj _ _ _).mp k.property |>.1
  have mem : i ∈ neighbors B k.val := by
    have a : (graphOf B).Adj i k.val := SimpleGraph.mem_neighborFinset _ _ _ |>.mp k.property
    simpa [neighbors] using a.symm
  have eq : valence (without B i) k.val + 1 = valence B k.val := by
    rw [← card_neighbors,← card_neighbors,Stack.deleted_neighbors ne,card_erase_add_one mem]
  have b := extend_size (spatial n) (without (without B i) k.val) (B:=without B i)
    (fun _ a => a.1)
  have p := partition (without B i) k.val
  have m := (spatial n).mono h
  rw [rank_W]
  omega

theorem site_of_pivot (h : FirstFailure n) (w : Witness B) (low : valence B i = 5)
    {q : Chart B i} {k l : Label B i} (pv : PivotData q k l) :
    ∃ s : FieldAt n, s ≠ 0 ∧ Site (W B i) (anchors k l) i k.val l.val s ∧
      ∀ x y : Triple (FieldAt n),
        (∃ u ∈ velocities (without B i), pinnedAt u k l ∧
          component u k.val = x ∧ component u l.val = y) ↔
        x = s • y ∧ ∑ j, (pos k.val j - pos l.val j) * y j = 0 := by
  obtain ⟨s,ns,rep⟩ := pivot_components pv
  obtain ⟨_,_,⟨⟨ne,zero⟩,_⟩,_⟩ := pv
  have lk : l.val ≠ k.val := fun eq => ne (Subtype.ext eq.symm)
  have inT (v : Fin n) (hv : v ∈ anchors k l) :
      v ≠ l.val ∧ v ≠ k.val ∧ v ∈ neighbors B i := by
    simpa [anchors] using hv
  have sub : anchors k l ⊆ neighbors B i := fun v hv => (inT v hv).2.2
  refine ⟨s,ns,⟨fun e => off_neighbors (e ▸ k.property),fun e => off_neighbors (e ▸ l.property),
    lk,old_W,?_,?_,?_,?_,?_⟩,rep⟩
  · intro e he
    have old : onSet (neighbors B i) e := ⟨sub he.1,sub he.2⟩
    refine ⟨pair_old old,(retained_one w low (pair_old old)).mp ((q.closed w low old).mpr ?_)⟩
    exact zero _ _ (fun h => (inT _ he.1).2.1 (congrArg Subtype.val h))
      (fun h => (inT _ he.1).1 (congrArg Subtype.val h))
      (fun h => (inT _ he.2).2.1 (congrArg Subtype.val h))
      (fun h => (inT _ he.2).1 (congrArg Subtype.val h))
  · intro v hv
    exact (Stack.rest_iff _).mpr ⟨fun e => off_neighbors (e ▸ sub hv),(inT v hv).2.1⟩
  · have mem := mem_erase.mpr ⟨lk,l.property⟩
    rw [anchors,card_erase_of_mem mem,card_erase_of_mem k.property,card_neighbors,low]
  · have d := dimension (@old_W n B i)
    have t := dimension (show incl (without B i) (oldPairs i) from fun _ g => away.mpr g.2)
    rw [motion_plane h w low] at t
    rw [rank_W] at d
    omega
  · intro y hy
    obtain ⟨u,hu,pin,r⟩ := (rep (s • y) y).mpr ⟨rfl,hy⟩
    refine ⟨u,by rw [velocities,bars_W];exact hu,?_,r⟩
    intro v hv
    have hp := pin ⟨v,sub hv⟩
      (fun eq => (inT _ hv).2.1 (congrArg Subtype.val eq))
      (fun eq => (inT _ hv).1 (congrArg Subtype.val eq))
    exact funext fun j => congrFun hp (some j)

/-- On a genuine pivot of a first discrepancy, deletion costs at least
four. A failure to cost six forces the indicated affine expression
over the old field, in either of the two remaining cases. -/
theorem single {A : Family (Edge (n+1))} {v : Fin (n+1)}
    (h : FirstFailure (n+1)) (w : Witness A) (low : valence A v = 5)
    {q : Chart A v} {k l : Label A v} (pv : PivotData q k l) :
    let R := W A v
    let d := spatial (n+1) R - spatial (n+1) (without R k.val)
    4 ≤ d ∧ d + 1 ≤ valence A k.val ∧
      (d < 6 → (d = 4 ∨ d = 5) ∧
        ∃ (β : FieldAt n) (ψ : Triple (FieldAt n)) (s : FieldAt (n+1)),
          s ≠ 0 ∧ s = renameField k.val β -
            ∑ j, renameField k.val (ψ j) * (pos k.val j - pos l.val j) ∧
          ∀ x y : Triple (FieldAt (n+1)),
            (∃ u ∈ velocities (without A v), pinnedAt u k l ∧
              component u k.val = x ∧ component u l.val = y) ↔
            x = s • y ∧ ∑ j, (pos k.val j - pos l.val j) * y j = 0) := by
  obtain ⟨s,ns,H,scope⟩ := site_of_pivot h w low pv
  have b := loss_four H
  have c := loss_le_degree k
  dsimp only
  refine ⟨by omega,by omega,fun bound => ⟨by omega,?_⟩⟩
  obtain ⟨β,ψ,eq⟩ := site_affine H (by omega)
  exact ⟨β,ψ,s,ns,eq,scope⟩

end Graver.Mover

import Graver.Anchor.Unpin
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Stack Twin Distribution
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {S R T : Finset (Fin n)} {a b j k l z : Fin n}
  {s : FieldAt n}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

def strip (B : Family (Edge n)) (S : Finset (Fin n)) :=
  meet B (retained touches (fun i => i ∈ S))

def pad (B : Family (Edge n)) (S T : Finset (Fin n)) :=
  join (strip B S) (onSet T)

def Lows (B : Family (Edge n)) (S : Finset (Fin n)) :=
  ∀ a ∈ S, valence B a = 5

def Apart (B : Family (Edge n)) (S : Finset (Fin n)) :=
  ∀ a ∈ S, ∀ b ∈ S, b ∉ neighbors B a

theorem strip_sub (m : a ∈ S) : incl (strip B S) (without B a) :=
  fun _ e => ⟨e.1,e.2 _ m⟩

theorem double_sub (ma : a ∈ S) (mb : b ∈ S) :
    incl (strip B S) (doubleDelete B a b) :=
  fun _ h => ⟨strip_sub ma _ h,h.2 _ mb⟩

theorem strip_two (a b : Fin n) : strip B {a,b} = doubleDelete B a b := by
  funext e
  apply propext
  constructor
  · exact double_sub (by simp) (by simp) _
  rintro ⟨⟨h,x⟩,y⟩
  refine ⟨h,fun i hi => ?_⟩
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact x
  exact y

theorem triangle (w : Witness B) (lo : Lows B S) (dis : Disjoint S T)
    (cl : incl (onSet T) (W B b)) :
    ∀ e, onSet T e → (spatial n).spans (strip B S) e := by
  intro e he
  have ok : retained touches (fun i => i ∈ S) e :=
    fun i mi t => Finset.disjoint_left.mp dis mi (inside he t)
  exact (w.deletion _ lo e ok).mp
    ((spatial _).spans_mono (fun _ g => g.1) (cl e he).2)

theorem padded (w : Witness B) (lo : Lows B S) (dis : Disjoint S T)
    (cl : incl (onSet T) (W B b)) :
    velocities (pad B S T) = velocities (strip B S) := by
  apply le_antisymm (vel_anti (fun _ m => .inl m))
  intro u h
  apply (vel_iff _ _).mpr
  rintro e (he|he)
  · exact (vel_iff _ _).mp h _ he
  exact (Submodule.mem_dualAnnihilator _).mp h _
    ((Isolated.spans_iff _ _ _).mp (triangle w lo dis cl _ he))

theorem pad_off (mb : b ∈ S) (out : b ∉ T) : incl (pad B S T) (oldPairs b) := by
  rintro e (m|m)
  · exact away.mpr (m.2 b mb)
  exact away.mpr (fun t => out (inside m t))

theorem restore_one (mb : b ∈ S) {w : Loads n} (hw : w ∈ Full (pad B S T) T)
    (cover : ∀ i ∈ neighbors B b, i ∈ T ∨ i = k ∨ i = l) (out : b ∉ T)
    (fk : leg b k w = 0) (fl : leg b l w = 0) :
    ∃ u ∈ velocities (strip B (S.erase b)), ∀ i, i ≠ b → component u i = vel w i := by
  let A := strip B (S.erase b)
  have eq : without A b = strip B S := by
    funext e
    apply propext
    constructor
    · rintro ⟨⟨he,ht⟩,off⟩
      refine ⟨he,fun i m => ?_⟩
      by_cases ib : i = b
      · exact ib.symm ▸ off
      exact ht i (mem_erase.mpr ⟨ib,m⟩)
    exact fun m => ⟨⟨m.1,fun _ j => m.2 _ (mem_erase.mp j).2⟩,m.2 _ mb⟩
  have onOld : w ∈ Full (without A b) T := by
    rw [eq,full_iff]
    exact ⟨vel_anti (fun _ m => .inl m) (full_iff.mp hw).1,(full_iff.mp hw).2⟩
  have bars (i) (hi : i ∈ neighbors A b) :
      rel b i ⬝ᵥ ((0 : Mover.Triple (FieldAt n)) - vel w i) = 0 := by
    rw [zero_sub,dotProduct_neg,neg_eq_zero]
    rcases cover i (restrict_neighbors (show incl A B from fun _ e => e.1) _ hi) with t|rfl|rfl
    · rw [(full_iff.mp hw).2 _ t,dotProduct_zero]
    · exact fk
    exact fl
  obtain ⟨z,hz,_,old⟩ := install onOld out 0 bars
  exact ⟨_,(full_iff.mp hz).1,fun i ne => (vel_eq z i).trans (old i ne)⟩

end Graver.Anchor

import Graver.Several.Plane
import Graver.Several.Grid
import Graver.Star.Spec
import Graver.Mover.Forbidden
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Mover Matrix
open scoped Classical
variable {n : ℕ} {B A : Family (Edge n)} {a k x y : Fin n} {T U : Finset (Fin n)}
set_option maxHeartbeats 700000

theorem test_pair (w : Loads n) (i j : Fin n) :
    pairRate i j (functional n w) = test w i j := by
  simp only [pairRate,comp_func,test,vel,rel,dotProduct,Pi.sub_apply]

theorem old_cl (off : a ∉ T) (rig : ∀ u ∈ velocities (without B a), ∀ i ∈ T, ∀ j ∈ T,
    pairRate i j u = 0) : incl (onSet T) (W B a) := by
  intro e he
  refine ⟨away.mpr (fun h => off (inside he h)),?_⟩
  by_contra miss
  obtain ⟨u,hu,one⟩ := separate miss
  have zero := rig u hu _ he.1 _ he.2
  rw [pair_value,one] at zero
  exact one_ne_zero zero

theorem dim_pin (h : FirstFailure n) (b : Witness B) (low : valence B a = 5)
    (off : a ∉ T) (card : 3 ≤ T.card) (cl : incl (onSet T) (W B a)) :
    finrank (FieldAt n) (pinsAt (univ.erase a) T (W B a)) = 2 := by
  have sub : T ⊆ univ.erase a :=
    fun _ m => mem_erase.mpr ⟨fun e => off (e ▸ m),mem_univ _⟩
  rw [pinned_dimension sub card cl old_W]
  have d := dimension (@old_W n B a)
  have t := dimension (show incl (without B a) (oldPairs a) from fun _ g => away.mpr g.2)
  rw [motion_plane h b low] at t
  rw [rank_W] at d
  change finrank (FieldAt n) (Motions (W B a) (oldPairs a)) = 2
  omega

theorem pick (card : 3 ≤ T.card) (cl : incl (onSet T) (W B a))
    (nx : k ≠ x) (ny : k ≠ y) (ax : a ≠ x) (ay : a ≠ y) (ak : a ≠ k)
    (u : Velocity n) (hu : u ∈ velocities (without B a))
    (rx : pairRate k x u = 1) (ry : pairRate k y u = 0) :
    ∃ w ∈ pinsAt (univ.erase a) T (W B a), test w k y = 0 ∧ test w k x ≠ 0 := by
  obtain ⟨e,ek,ex⟩ := edge_pair nx
  obtain ⟨f,fk,fy⟩ := edge_pair ny
  let D := Spokes.add (W B a) f
  have hd : incl (onSet T) D := fun _ g => .inl (cl _ g)
  have miss : ¬ (spatial n).spans D e := by
    intro sp
    have hu' : u ∈ velocities (W B a) := by rw [velocities,bars_W]; exact hu
    have mem : u ∈ velocities D := by
      apply (Twin.vel_iff _ _).mpr
      rintro g (hg|rfl)
      · exact (Twin.vel_iff _ _).mp hu' _ hg
      exact (Twin.edge_rate ny fk fy u).symm.trans ry
    have zero := (Submodule.mem_dualAnnihilator _).mp mem _
      ((Isolated.spans_iff _ _ _).mp sp)
    exact one_ne_zero ((rx.symm.trans (Twin.edge_rate nx ek ex u)).trans zero)
  have exw : ∃ w ∈ Full D T, loadRow e ⬝ᵥ w ≠ 0 := by
    by_contra! h
    exact miss (pin_spans card hd h)
  obtain ⟨w,hw,nz⟩ := exw
  have vh : functional n w ∈ velocities (W B a) :=
    Twin.vel_anti (fun _ g => .inl g) (full_iff.mp hw).1
  let z : Loads n := fun t => if t.1 = a then 0 else w t
  have eq (i) (hi : i ≠ a) : vel z i = vel w i := by funext j; simp [z,vel,hi]
  have hz : z ∈ pinsAt (univ.erase a) T (W B a) := by
    apply pinned_iff.mpr
    constructor
    · rintro i (h|h) j
      · simp at h; simp [z,h]
      simp [z,(pinned_iff.mp hw).1 i (.inr h) j]
    intro g hg
    have old := away.mp hg.1
    have ne : g.val.1 ≠ g.val.2 := ne_of_lt g.property
    rw [← test_eval z ne (.inl rfl) (.inr rfl),test,
      eq _ (fun e => old (.inl e)),eq _ (fun e => old (.inr e)),← test,
      test_eval w ne (e:=g) (.inl rfl) (.inr rfl)]
    exact (Twin.vel_iff _ _).mp vh _ hg
  refine ⟨z,hz,?_,?_⟩
  · rw [test,eq _ ak.symm,eq _ ay.symm,← test,test_eval w ny fk fy]
    exact (pinned_iff.mp hw).2 _ (.inr rfl)
  rw [test,eq _ ak.symm,eq _ ax.symm,← test,test_eval w nx ek ex]
  exact nz

end Graver.Several

import Graver.Several.Tracks
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Mover Matrix
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {a x y k : Fin n}
set_option maxHeartbeats 900000

theorem pins_false (h : FirstFailure n) (b : Witness B) (low : valence B a = 5)
    (pins : Star.Pins B a k x y)
    (ind : ∀ s t, ∃ u ∈ velocities (without B a), pairRate k x u = s ∧ pairRate k y u = t) : False := by
  obtain ⟨p,q,pq,kp,kq,xy,xoff,yoff,old,fix⟩ := pins
  let T : Finset (Fin n) := {k,p,q}
  let V := pinsAt (univ.erase a) T (W B a)
  simp only [mem_insert,mem_singleton,not_or] at old
  obtain ⟨ak,ap,aq,ax,ay⟩ := old
  have nx : k ≠ x := fun e => xoff (by simp [← e])
  have ny : k ≠ y := fun e => yoff (by simp [← e])
  have off : a ∉ T := by simp [T,ak,ap,aq]
  have sz : 3 ≤ T.card := by simp [T,pq,kp,kq]
  have cl : incl (onSet T) (W B a) := by
    apply old_cl off
    intro u hu i hi j hj
    obtain ⟨_,r,s,t,_⟩ := fix u hu
    have diag (i : Fin n) : pairRate i i u = 0 := by simp [pairRate]
    simp only [T,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact diag _ | assumption | rw [exchange]; assumption
  have testAll (w : Loads n) (hw : w ∈ V) :
      test w x y = 0 ∧ ∀ z ∈ ({x,y} : Finset _), z ∉ T → test w k z = 0 → vel w z = 0 := by
    have hu : functional n w ∈ velocities (W B a) :=
      (Twin.vel_iff _ _).mpr (pinned_iff.mp hw).2
    rw [velocities,bars_W] at hu
    obtain ⟨t,_,_,_,rule⟩ := fix _ hu
    have pin (j) (hj : j ∈ T) : vel w j = 0 :=
      funext fun i => (pinned_iff.mp hw).1 j (.inr hj) i
    simp only [test_pair] at rule t
    refine ⟨t,fun z hz oz kz => ?_⟩
    obtain ⟨pz,qz⟩ := rule z hz kz
    exact three_pins w kp kq pq oz (pin k (by simp [T])) (pin p (by simp [T]))
      (pin q (by simp [T])) kz pz qz
  have nk (w : Loads n) (hw : w ∈ V) (j) (nz : test w k j ≠ 0) : vel w j ≠ 0 := by
    intro z
    have pin : vel w k = 0 :=
      funext fun i => (pinned_iff.mp hw).1 k (.inr (by simp [T])) i
    exact nz (by simp [test,pin,z])
  apply tracks_from_axes (dim_pin h b low off sz cl) (x:=x) (y:=y)
    (fun _ m => (testAll _ m).1)
  · obtain ⟨u,hu,rx,ry⟩ := ind 1 0
    obtain ⟨w,hw,z,t⟩ := pick sz cl nx ny ax ay ak u hu rx ry
    exact ⟨w,hw,(testAll w hw).2 y (by simp) yoff z,nk w hw _ t⟩
  obtain ⟨u,hu,rx,ry⟩ := ind 0 1
  obtain ⟨w,hw,z,t⟩ := pick sz cl ny nx ay ax ak u hu ry rx
  exact ⟨w,hw,(testAll w hw).2 x (by simp) xoff z,nk w hw _ t⟩

end Graver.Several

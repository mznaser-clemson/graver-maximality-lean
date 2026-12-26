import Graver.Several.Fixed
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Mover Twin Isolated Stack Generic
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {i : Fin n}
set_option maxHeartbeats 650000

theorem pinned_motion {q : Chart B i} {k l : Label B i} (pv : PivotData q k l) :
    ∃ u ∈ velocities B, pinnedAt u k l ∧ u (loadRow q.e) = 1 := by
  obtain ⟨p,hp,_,⟨r,rep,pin⟩,_⟩ := pv
  let m : Plane n := (1,q.t)
  let d := fun j => r j m - q.rep j m
  have skew (a b : Label B i) : p.P a (d b) = -p.P b (d a) := by
    simp only [d,map_sub]
    linear_combination q.represents p hp a b m - rep a b m
  obtain ⟨z,hz,eq⟩ := global_shift p hp d skew
  have keep : z ∈ velocities B := vel_anti (fun _ _ => trivial) hz
  have hm : q.motion m = q.X + q.t • q.Y := by simp [Chart.motion,m]
  refine ⟨z + q.motion m, (velocities B).add_mem keep (hm.symm ▸ q.extendsBars),?_,?_⟩
  · intro a ak al
    rw [map_add,eq]
    change r a m - augment a.val (q.motion m) + augment a.val (q.motion m) = 0
    rw [sub_add_cancel,pin a ak al]
  rw [hm,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
    (vel_iff _ _).mp hz _ trivial,q.xe,q.ye,smul_zero,add_zero,zero_add]

theorem join_star (u z : Velocity n) (hu : u ∈ velocities (without B i))
    (same : ∀ j ∈ neighbors B i, component u j = component z j)
    (kill : ∀ j ∈ neighbors B i, pairRate i j z = 0) :
    ∃ w ∈ velocities B, ∀ j ∈ neighbors B i, component w j = component z j := by
  let a : Loads n := fun t => if t.1 = i then component z i t.2 else component u t.1 t.2
  let w := functional n a
  have old (t : Fin n) (ne : t ≠ i) : component w t = component u t := by
    funext j
    simp [w,a,comp_func,ne]
  have eq (t) (m : t ∈ neighbors B i) : component w t = component z t :=
    (old t (fun e => off_neighbors (e ▸ m))).trans (same _ m)
  have atI : component w i = component z i := by
    funext j
    simp [w,a,comp_func]
  refine ⟨w,(vel_iff _ _).mpr ?_,eq⟩
  intro e he
  by_cases hi : touches e i
  · obtain ⟨j,ne,hj⟩ : ∃ j, i ≠ j ∧ touches e j := by
      rcases hi with t|t
      · exact ⟨e.val.2,t ▸ (ne_of_lt e.property),.inr rfl⟩
      exact ⟨e.val.1,t ▸ (ne_of_gt e.property),.inl rfl⟩
    have m : j ∈ neighbors B i := (One.graph_adj _ _ _).mpr ⟨ne,e,he,hi,hj⟩
    rw [← edge_rate ne hi hj]
    simpa only [pairRate,atI,eq _ m] using kill j m
  have left : e.val.1 ≠ i := fun t => hi (.inl t)
  have right : e.val.2 ≠ i := fun t => hi (.inr t)
  rw [← pair_value]
  have good := (vel_iff _ _).mp hu e ⟨he,hi⟩
  rw [← pair_value] at good
  simpa only [pairRate,old _ left,old _ right] using good

end Graver.Several

import Graver.Bridge.Rigid

noncomputable section
namespace Graver.Bridge
open Spokes Spatial Spatial.Frame Generic Submodule
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

theorem replace_rep (q : Chart B v) (p : Frame (Label B v) (FieldAt n) (Aug n))
    (hp : ∀ i, p.P i = P i.val) (r : Label B v → Plane n →ₗ[FieldAt n] Aug n)
    (rep : p.Represents q.R r) (m : Plane n) :
    ∃ u ∈ velocities (without B v), ∀ i : Label B v, augment i.val u = r i m := by
  let d := fun i => r i m - q.rep i m
  have skew (i j) : p.P i (d j) = -p.P j (d i) := by
    simp only [d,map_sub]
    linear_combination q.represents p hp i j m - rep i j m
  obtain ⟨z,hz,eq⟩ := global_shift p hp d skew
  have keep : z ∈ velocities (without B v) :=
    dualAnnihilator_anti (rows_mono _ (show incl (without B v) (allEdges (Edge n))
      from fun _ _ => trivial)) hz
  exact ⟨z + q.motion m, add_mem keep (add_mem (Submodule.smul_mem _ _ q.hx)
      (Submodule.smul_mem _ _ q.hy)),fun i => by
        rw [map_add,eq]; exact sub_add_cancel _ _⟩

section
variable {I K V : Type} [Fintype I] [Field K] [CharZero K] [AddCommGroup V] [Module K V]

private theorem pin_unique (p : Frame I K V) (k l : I) (x y : I → V)
    (xpin : ∀ i, i ≠ k → i ≠ l → x i = 0)
    (ypin : ∀ i, i ≠ k → i ≠ l → y i = 0)
    (eq : ∀ i j, p.P i (x j) + p.P j (x i) = p.P i (y j) + p.P j (y i)) :
    x k = y k ∧ x l = y l := by
  have diag (i) : p.P i (x i - y i) = 0 := by
    rw [map_sub]
    linear_combination eq i i / 2
  have off (i j) (ik : i ≠ k) (il : i ≠ l) : p.P i (x j - y j) = 0 := by
    have h := eq i j
    rw [xpin i ik il,ypin i ik il,map_zero,add_zero,add_zero] at h
    rw [map_sub,h,sub_self]
  constructor
  · apply sub_eq_zero.mp
    apply p.separates l
    intro i il
    by_cases ik : i = k
    · subst i; exact diag k
    · exact off i k ik il
  · apply sub_eq_zero.mp
    apply p.separates k
    intro i ik
    by_cases il : i = l
    · subst i; exact diag l
    · exact off i l ik il
end

def pinnedAt (u : Velocity n) (k l : Label B v) :=
  ∀ i : Label B v, i ≠ k → i ≠ l → augment i.val u = 0

theorem match_pinned (q : Chart B v) (p : Frame (Label B v) (FieldAt n) (Aug n))
    (hp : ∀ i, p.P i = P i.val) (r : Label B v → Plane n →ₗ[FieldAt n] Aug n)
    (rep : p.Represents q.R r) (k l : Label B v) (pinned : Pinned r k l)
    (u : Velocity n) (hu : u ∈ velocities (without B v)) (pin : pinnedAt u k l) :
    ∃ m, augment k.val u = r k m ∧ augment l.val u = r l m := by
  let m := (u (loadRow q.e),u (loadRow q.f))
  refine ⟨m,pin_unique p k l (fun i => augment i.val u) (fun i => r i m)
    pin (fun i ik il => pinned i ik il m) ?_⟩
  intro i j
  rw [← rep i j m,q.eval,hp,hp,P_apply,P_apply]
  have hz := zero_pairs _ (q.residual u hu) i j
  have eq : pairRate i.val j.val u = pairRate i.val j.val (q.motion m) := by
    apply sub_eq_zero.mp
    rw [pairRate,pairRate,← Finset.sum_sub_distrib]
    unfold pairRate at hz
    refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro a _
    simp only [component,LinearMap.sub_apply,m]
    ring
  exact (mixed i.val j.val u).trans (congrArg Neg.neg eq)

theorem pivot_plane {q : Chart B v} {k l : Label B v} (h : PivotData q k l) :
    ∃ σ : FieldAt n, σ ≠ 0 ∧ ∀ x y : Aug n,
      (∃ u ∈ velocities (without B v), pinnedAt u k l ∧
        augment k.val u = x ∧ augment l.val u = y) ↔
      x = σ • y ∧ P k.val y = 0 ∧ P l.val y = 0 := by
  obtain ⟨p,hp,⟨_,σ,nz,scope⟩,⟨r,rep,pin⟩,_⟩ := h
  refine ⟨σ,nz,fun x y => ?_⟩
  rw [← hp,← hp,← (scope r rep pin).1 x y]
  constructor
  · rintro ⟨u,hu,ph,rfl,rfl⟩
    obtain ⟨m,ek,el⟩ := match_pinned q p hp r rep k l pin u hu ph
    exact ⟨m,ek.symm,el.symm⟩
  · rintro ⟨m,rfl,rfl⟩
    obtain ⟨u,hu,eq⟩ := replace_rep q p hp r rep m
    refine ⟨u,hu,?_,eq k,eq l⟩
    intro i ik il
    rw [eq,pin i ik il m]
end Graver.Bridge


import Graver.Mixed.Lift
noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution Isolated
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000


variable {n : ℕ} {B F : Family (Graver.Edge (n+1))} {c w v : Fin (n+1)}
variable {E : Basis J (FieldAt (n+1)) (Col (n+1))}

structure Pencil (s : Series B v F) (E : Basis J (FieldAt (n+1)) (Col (n+1)))
    (c w : Fin (n+1)) where
  D : Lin (n+1)
  prev : OldD (renameField v) D E (std _)
  different : c ≠ w
  center : D (P c) = 0
  mate : D (P w) = 0
  nz : D (P v) ≠ 0
  kill : D (P v) s.dir = 0
  fresh : s.t ∉ Set.range (renameField v)

theorem parallel (s : Series B v F) (f g : Coeff (n+1)) (hf : f s.dir = 0)
    (hg : g s.dir = 0) (x y : Modes (n+1)) : f x * g y = f y * g x := by
  have val (d : Coeff (n+1)) (hd : d s.dir = 0) (m : Modes (n+1)) :
      d m = (m 1 - s.t * m 0) * d (std _ 1) := by
    have eq : m = m 0 • std (n+1) 0 + m 1 • std (n+1) 1 := by
      funext i
      fin_cases i <;> simp [std,Pi.single_apply]
    rw [Series.dir,map_add,map_smul,smul_eq_mul] at hd
    conv => lhs; rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linear_combination m 0 * hd
  rw [val f hf x,val f hf y,val g hg x,val g hg y]
  ring

theorem Pencil.wedge {s : Series B v F} (p : Pencil s E c w) (hE : TetraAt E)
    {Q : Quad (n+1)} (prev : OldQ (renameField v) Q E (std _))
    (kill : Q (P v) (P v) s.dir = 0) : WedgeZero Q p.D := by
  letI := (renameField v).toAlgebra
  apply freshWedge (F:=FieldAt n) Q p.D E (std _) prev p.prev (pos v) (Generic.independent v)
  rw [← hE]
  exact parallel s _ _ kill p.kill

/-- Polarize on a secant of the retained frame. If its mixed term survives,
the determinant with D vanishes at four independent columns, hence also
at the fresh column where D is nonzero. -/
theorem Pencil.secant {s : Series B v F} (p : Pencil s E c w) (hE : TetraAt E)
    {Q : Quad (n+1)} (prev : OldQ (renameField v) Q E (std _))
    (kill : Q (P v) (P v) s.dir = 0) {i j : Fin (n+1)}
    (ij : i ≠ j) (ic : i ≠ c) (iw : i ≠ w) (jc : j ≠ c) (jw : j ≠ w)
    (zi : Q (P i) (P i) = 0) (zj : Q (P j) (P j) = 0) :
    Q (P i) (P j) s.dir + Q (P j) (P i) s.dir = 0 := by
  let a := Q (P i) (P j) + Q (P j) (P i)
  have wed := p.wedge hE prev kill
  have test (m : Modes (n+1)) : a s.dir * p.D (P v) m = 0 := by
    let d := a s.dir • p.D.flip m - a m • p.D.flip s.dir
    have z (x : Col (n+1)) : d x = a s.dir * p.D x m - a m * p.D x s.dir := rfl
    have q1 : Q (P i + P j) (P i + P j) = a := by
      simp only [a,map_add,LinearMap.add_apply,zi,zj,zero_add,add_zero]
      exact add_comm _ _
    have q2 : Q (P i - P j) (P i - P j) = -a := by
      simp only [a,map_sub,LinearMap.sub_apply,zi,zj,zero_sub,sub_zero]
      abel
    have h := wed (P i + P j) s.dir m
    have g := wed (P i - P j) s.dir m
    rw [q1,map_add] at h
    change a s.dir * (p.D (P i) m + p.D (P j) m) = a m * (p.D (P i) s.dir + p.D (P j) s.dir) at h
    rw [q2,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.neg_apply] at g
    have zero : d = 0 := by
      apply span_four {i,j,c,w} (by simp [ij,ic,iw,jc,jw,p.different])
      intro t ht
      rw [z,LinearMap.zero_apply]
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl
      · linear_combination (h - g)/2
      · linear_combination (h + g)/2
      · simp [p.center]
      · simp [p.mate]
    have r := z (P v)
    rwa [zero,LinearMap.zero_apply,p.kill,mul_zero,sub_zero,eq_comm] at r
  change a s.dir = 0
  apply Classical.byContradiction
  intro nz
  apply p.nz
  apply LinearMap.ext
  exact fun m => (mul_eq_zero.mp (test m)).resolve_left nz

end Graver.Mixed

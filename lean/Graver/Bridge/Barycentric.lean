import Graver.Bridge.Selection
import Graver.Divisor.Nonbip

/-! Barycentric coordinates when the fifth homogeneous column varies. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset MvPolynomial Filter Topology
open Graver.Placement Divisor
variable {n : ℕ} {U X : Finset (Fin n)} {A F : Family (Edge n)}
  {v : Fin n} {p : Slot n → ℝ}

def vary (p : Slot n → ℝ) (v : Fin n) (y : Three) (j : Slot n) :=
  if j.1 = v then y j.2 else p j

def basePt (p : Slot n → ℝ) (v : Fin n) := Divisor.selectSlots (slots v) p

theorem vary_base (p : Slot n → ℝ) (v : Fin n) :
    vary p v (basePt p v) = p := by
  funext j
  obtain ⟨i,k⟩ := j
  by_cases h : i = v
  · subst i; simp [vary,basePt,slots,selectSlots]
  · simp [vary,h]

theorem vary_diff (p : Slot n → ℝ) (v : Fin n) (x : Three) (i : Slot n) :
    DifferentiableAt ℝ (fun y => vary p v y i) x := by
  by_cases h : i.1 = v
  · simp only [vary,h,if_true]; fun_prop
  · simp only [vary,if_neg h]; fun_prop

theorem regular_old {i : Fin n} (ne : i ≠ v) (x : Three) :
    RegularVec (vary p v) x (fun _ => basePt p i) := by
  intro k
  simpa [vary,ne,slots,basePt,selectSlots] using
    (Regular.coordinate (F:=vary p v) (x:=x) (i,k))

theorem regular_fresh (p : Slot n → ℝ) (v : Fin n) (x : Three) :
    RegularVec (vary p v) x (fun y => Divisor.point y) := by
  apply RegularVec.point
  intro k
  simpa [vary] using (Regular.coordinate (F:=vary p v) (x:=x) (v,k))

structure Anchors (p : Slot n → ℝ) (v : Fin n) where
  a : Fin 4 → Fin n
  off : ∀ i, a i ≠ v
  L : Vec ≃ₗ[ℝ] Vec
  cols : ∀ i, L (basisFrame i) = columnAt p (a i)

namespace Anchors
variable (D : Anchors p v)

def mat : Matrix (Fin 4) (Fin 4) (Poly n) :=
  Matrix.of fun i j => ![MvPolynomial.X (D.a j,0),MvPolynomial.X (D.a j,1),
    MvPolynomial.X (D.a j,2),1] i

def realMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => columnAt p (D.a j) i

theorem mat_eval (y : Three) :
    (aeval (vary p v y)).mapMatrix D.mat = D.realMat := by
  ext i j
  change aeval (vary p v y) (D.mat i j) = _
  fin_cases i <;> simp [mat,realMat,columnAt,Divisor.point,selectSlots,slots,vary,D.off]

theorem matrix_apply (z : Vec) : D.realMat *ᵥ z = D.L z := by
  funext i
  have eq := congrFun (expand D.L.toLinearMap z) i
  simp only [LinearEquiv.coe_coe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,D.cols] at eq
  simpa [mulVec,dotProduct,realMat,mul_comm] using eq.symm

theorem det_ne : D.realMat.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b h
  rw [matrix_apply,matrix_apply] at h
  exact D.L.injective h

theorem regular_inverse (x : Three) (i j : Fin 4) :
    Regular (vary p v) x (fun _ => D.L.symm (basisFrame j) i) := by
  refine ⟨D.mat.adjugate i j,D.mat.det,Eventually.of_forall ?_⟩
  intro y
  rw [AlgHom.map_det,D.mat_eval]
  refine ⟨D.det_ne,?_⟩
  have eq := D.matrix_apply (D.L.symm (basisFrame j))
  rw [D.L.apply_symm_apply] at eq
  have e := congrArg (fun u => D.realMat.adjugate *ᵥ u) eq
  change D.realMat.adjugate *ᵥ (D.realMat *ᵥ _) = D.realMat.adjugate *ᵥ basisFrame j at e
  have bb : basisFrame j = Pi.single j 1 := by funext t; simp [basisFrame,Pi.single_apply,eq_comm]
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,bb,mulVec_single_one] at e
  have r := congrFun e i
  rw [mul_comm]
  have h := congrArg (fun m : Matrix (Fin 4) (Fin 4) ℝ => m i j)
    ((aeval (vary p v y)).map_adjugate D.mat)
  rw [D.mat_eval] at h
  rw [bb]
  exact r.trans h.symm

theorem regular_coord (x : Three) (i : Fin 4) :
    Regular (vary p v) x (fun y => D.L.symm (Divisor.point y) i) := by
  have e (y : Three) := congrFun (expand D.L.symm.toLinearMap (Divisor.point y)) i
  simp only [LinearEquiv.coe_coe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
  simp only [e]
  exact Regular.sum univ _ fun j => ((regular_fresh p v x) j).mul (D.regular_inverse x i j)
end Anchors
end Graver.Deletion

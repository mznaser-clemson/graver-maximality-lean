import Graver.Boundary.Trace
/-! # Polynomial equations for a prescribed line on a clique -/
noncomputable section
namespace Graver.TraceBuild
open Spokes Complete Finset Module Submodule Comparison FlatProof Boundary
open scoped Classical
attribute [local instance 2000] OreLocalization.instAlgebra
set_option maxHeartbeats 500000
variable {n : ℕ} {S T U : Finset (Fin n)} {v c u : Fin n}
    {G F : Family (Edge n)} {e : Edge n}


abbrev forms (G : Family (Edge n)) := rows (FieldAt n) (Zero.row true) G

def polynomialRow (e : Edge n) := One.testRow true (MvPolynomial.X : Slot n → Poly n) e

theorem row_eval (e : Edge n) (s : Slot n) :
    algebraMap (Poly n) (FieldAt n) (polynomialRow e s) = Zero.row true e s := by
  rw [polynomialRow,One.eval_row]
  rfl

theorem poly_off (he : onSet T e) (out : u ∉ T) (j : Fin 3) : polynomialRow e (u,j) = 0 := by
  have a : u ≠ e.val.1 := fun h => out (h.symm ▸ he.1)
  have b : u ≠ e.val.2 := fun h => out (h.symm ▸ he.2)
  simp [polynomialRow,One.testRow,One.direct,a,b]

theorem poly_fixed (he : onSet T e) (out : u ∉ T)
    (z : Crossing.V (FieldAt n)) (s : Slot n) :
    MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n)) (Crossing.draw u z) (polynomialRow e s) =
      algebraMap (Poly n) (FieldAt n) (polynomialRow e s) := by
  have a : e.val.1 ≠ u := fun h => out (h ▸ he.1)
  have b : e.val.2 ≠ u := fun h => out (h ▸ he.2)
  rw [polynomialRow,One.eval_row,One.eval_row]
  simp only [One.testRow,One.direct,Zero.spoke,Function.comp_apply,MvPolynomial.eval₂Hom_X',
    Crossing.draw,if_neg a,if_neg b]
  rfl

structure Line (T U : Finset (Fin n)) where
  p : Edge n → Poly n
  pivot : Edge n
  sub : U ⊆ T
  nz : onSet U pivot
  fixed : ∀ u ∉ T, ∀ z e, MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n))
    (Crossing.draw u z) (p e) = algebraMap (Poly n) (FieldAt n) (p e)
  supp : ∀ e, p e ≠ 0 ↔ onSet U e

namespace Line
variable (L : Line T U)

def pval (e : Edge n) := algebraMap (Poly n) (FieldAt n) (L.p e)

theorem nonzero (e : Edge n) : L.pval e ≠ 0 ↔ onSet U e := by
  rw [← L.supp]
  exact (IsFractionRing.injective (Poly n) (FieldAt n)).ne_iff' (map_zero _)

theorem pivot_mem : onSet T L.pivot := ⟨L.sub L.nz.1,L.sub L.nz.2⟩

def diff (e : Edge n) (s : Slot n) :=
  if onSet T e then L.p L.pivot * polynomialRow e s - L.p e * polynomialRow L.pivot s else 0

def augment (u : Fin n) (out : u ∉ T) : CofactorFan.Extra u where
  poly := L.diff
  off := by
    intro e j
    by_cases h : onSet T e
    · simp [diff,h,poly_off h out,poly_off L.pivot_mem out]
    simp [diff,h]
  fixed := by
    intro z e s
    by_cases h : onSet T e
    · simp only [diff,if_pos h,map_sub,map_mul]
      exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (L.fixed u out z _) (poly_fixed h out z s))
        (congrArg₂ (· * ·) (L.fixed u out z _) (poly_fixed L.pivot_mem out z s))
    simp [diff,h]

def vector (e : Edge n) : Slot n → FieldAt n :=
  fun s => algebraMap (Poly n) (FieldAt n) (L.diff e s)

theorem vector_eq (he : onSet T e) : L.vector e =
    L.pval L.pivot • Zero.row true e - L.pval e • Zero.row true L.pivot := by
  funext s
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [vector,diff,if_pos he,map_sub,map_mul,map_mul,row_eval,row_eval]; rfl

theorem vector_zero (he : ¬ onSet T e) : L.vector e = 0 := by
  funext s
  simp [vector,diff,he]

def system (G : Family (Edge n)) :=
  span (FieldAt n) (Set.range L.vector) ⊔ forms G

def cost (G : Family (Edge n)) := finrank (FieldAt n) ↥(L.system G)

def present (G : Family (Edge n)) := Zero.row true L.pivot ∉ L.system G

end Line
end Graver.TraceBuild

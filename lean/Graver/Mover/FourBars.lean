import Graver.Mover.Ratio
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Recovering the pivot ratio from four bar equations -/
noncomputable section
namespace Graver.Mover
open Matrix MvPolynomial
variable {K L : Type*} [Field K] [Field L]
abbrev Triple (K : Type*) := Fin 3 → K

/-- The four neighbors of k are indexed by none and some i.
Positions are relative to the mate at the origin. Each velocity is
linear in the mate velocity y and an optional extra coordinate t. -/
structure Neighbors (K : Type*) [Field K] where
  p : Option (Fin 3) → Triple K
  u : Option (Fin 3) → Fin 3 → Triple K
  a : Option (Fin 3) → Triple K
  independent : (Matrix.of (fun i j => p none j - p (some i) j)).det ≠ 0

namespace Neighbors
variable (N : Neighbors K) (f : Poly K →+* L)

def velocity (v : Option (Fin 3)) (y : Triple L) (t : L) : Triple L :=
  fun j => (∑ k, f (C (N.u v k j)) * y k) + f (C (N.a v j)) * t

def Bar (v : Option (Fin 3)) (y : Triple L) (s t : L) :=
  ∑ j, (f (X j) - f (C (N.p v j))) * (s * y j - N.velocity f v y t j) = 0

def Restores (s : L) :=
  ∀ y : Triple L, (∑ j, f (X j) * y j) = 0 → ∃ t : L, ∀ v, N.Bar f v y s t

def row (v : Option (Fin 3)) (w : Triple K) : Poly K :=
  ∑ j, (X j - C (N.p v j)) * C (w j)

theorem row_degree (v : Option (Fin 3)) (w : Triple K) : (N.row v w).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le

def M := Matrix.of (fun i j => N.p none j - N.p (some i) j)

def solve (w : Option (Fin 3) → Triple K) (r : Fin 3) : Poly K :=
  ∑ i, C (N.M⁻¹ r i) * (N.row (some i) (w (some i)) - N.row none (w none))

theorem solve_degree (w : Option (Fin 3) → Triple K) (r : Fin 3) :
    (N.solve w r).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_sub _ _).trans (max_le (N.row_degree _ _) (N.row_degree _ _))

theorem bar_eq {y : Triple L} {s t : L} {v : Option (Fin 3)} (h : N.Bar f v y s t) :
    ∑ j, (f (X j) - f (C (N.p v j))) * (s*y j) =
      (∑ k, f (N.row v (N.u v k)) * y k) + f (N.row v (N.a v)) * t := by
  simp only [Bar,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at h
  rw [h]
  simp only [velocity,row,mul_add,Finset.sum_add_distrib,Finset.mul_sum,map_sum,
    map_mul,map_sub,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem difference {y : Triple L} {s t : L} (h : ∀ v, N.Bar f v y s t) (i : Fin 3) :
    ∑ j, f (C (N.M i j)) * (s*y j) =
    (∑ k, (f (N.row (some i) (N.u (some i) k)) - f (N.row none (N.u none k))) * y k) +
      (f (N.row (some i) (N.a (some i))) - f (N.row none (N.a none))) * t := by
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [sub_add_sub_comm,← N.bar_eq f (h _),← N.bar_eq f (h _),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [M,of_apply,map_sub]
  ring

theorem left_inverse (v : Triple L) (r : Fin 3) :
    ∑ i, f (C (N.M⁻¹ r i)) * ∑ j, f (C (N.M i j)) * v j = v r := by
  have inv : N.M⁻¹ * N.M = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr N.independent)
  have eq (j) : ∑ i, f (C (N.M⁻¹ r i)) * (f (C (N.M i j)) * v j) =
      (if r = j then 1 else 0) * v j := by
    have e := congrArg (fun m => f (C (m r j))) inv
    by_cases he : r = j <;>
      simp only [mul_apply,map_sum,map_mul,one_apply,he,ite_true,ite_false,map_one,map_zero] at e <;>
      simp only [← mul_assoc,← Finset.sum_mul,e,he,ite_true,ite_false]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [eq]

def elimination {s : L} (h : N.Restores f s) : Elimination f s where
  U r j := N.solve (fun v => N.u v j) r
  A := N.solve N.a
  degree := fun _ _ => N.solve_degree _ _
  solves := by
    intro y hy
    obtain ⟨t,ht⟩ := h y hy
    refine ⟨t,fun r => ?_⟩
    have eq := N.left_inverse f (fun j => s * y j) r
    simp only [N.difference f ht,mul_add,Finset.sum_add_distrib] at eq
    rw [← eq]
    simp only [solve,map_sum,map_mul,map_sub,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]

theorem affine {s : L} (h : N.Restores f s) (inj : Function.Injective f) :
    ∃ (β : K) (ψ : Triple K), s = f (C β) - ∑ i, f (C (ψ i)) * f (X i) :=
  (N.elimination f h).form inj

end Neighbors
end Graver.Mover

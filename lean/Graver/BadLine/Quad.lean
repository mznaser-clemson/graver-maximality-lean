import Graver.BadLine.Axes

/-! Pinning two adjacent centers in the cofactor matrix turns each
remaining pair rate into a difference of scalars times two brackets. -/
noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

section Algebra
variable {K : Type} [Field K]

def area (x y z : Fin 3 → K) :=
  (x 0 - z 0) * (y 1 - z 1) - (x 1 - z 1) * (y 0 - z 0)

theorem quad_factor (F : (Fin 3 → K) →ₗ[K] K) (d : Fin 3 → K)
    (ne : d 0 ≠ 0) (h : F (square d) = 0) :
    ∃ a b : K, ∀ x, F (square x) = (d 0 * x 1 - d 1 * x 0) * (a * x 0 + b * x 1) := by
  let u := F ![1,0,0]
  let w := F ![0,1,0]
  let t := F ![0,0,1]
  have eq (x : Fin 3 → K) : F (square x) = x 0 ^ 2 * u + x 0 * x 1 * w + x 1 ^ 2 * t := by
    have exp : square x = x 0 ^ 2 • ![1,0,0] + (x 0 * x 1) • ![0,1,0] +
        x 1 ^ 2 • ![0,0,1] := by
      funext j
      fin_cases j <;> norm_num [square,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
    rw [exp,map_add,map_add,map_smul,map_smul,map_smul]
    rfl
  rw [eq] at h
  refine ⟨(d 0 * w + d 1 * t) / (d 0)^2,t / d 0,?_⟩
  intro x
  rw [eq]
  field_simp
  linear_combination x 0 ^ 2 * d 0 * h

theorem line_factor {a b u w : K} (d : Fin 3 → K) (ne : d 0 ≠ 0)
    (h : a * d 0 + b * d 1 = u * d 0 + w * d 1) :
    ∃ r : K, ∀ x : Fin 3 → K, a * x 0 + b * x 1 =
      u * x 0 + w * x 1 + r * (d 0 * x 1 - d 1 * x 0) := by
  refine ⟨(b-w)/d 0,?_⟩
  intro x
  field_simp
  linear_combination x 0 * h

end Algebra

def bracket (i j c : Fin n) := area (pos i) (pos j) (pos c)

theorem pos_diff (ij : i ≠ j) : (pos i - pos j) 0 ≠ 0 := by
  have h : (MvPolynomial.X (i,(0:Fin 3)) : Poly n) ≠ MvPolynomial.X (j,(0:Fin 3)) := by
    intro e
    exact ij (congrArg Prod.fst (MvPolynomial.X_injective (R:=ℚ) e))
  exact sub_ne_zero.mpr ((IsFractionRing.injective (Poly n) (FieldAt n)).ne h)

theorem bracket_ne (ij : i ≠ j) (ic : i ≠ c) (jc : j ≠ c) : bracket i j c ≠ 0 := by
  let x : Slot n → ℚ := fun s =>
    if s.1 = i then (if s.2 = 0 then 1 else 0)
    else if s.1 = j then (if s.2 = 1 then 1 else 0) else 0
  let y := fun a : Fin n => fun b : Fin 3 => (MvPolynomial.X (a,b) : Poly n)
  let P := (y i 0 - y c 0) * (y j 1 - y c 1) - (y i 1 - y c 1) * (y j 0 - y c 0)
  intro h
  have hp : P = 0 := by
    apply IsFractionRing.injective (Poly n) (FieldAt n)
    simp only [P,map_sub,map_mul,map_zero]
    exact h
  have hz := congrArg (MvPolynomial.eval x) hp
  norm_num [P,x,y,ij.symm,ic.symm,jc.symm] at hz

end Graver.BadLine

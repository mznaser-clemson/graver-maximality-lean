import Graver.Graph
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-! Midpoint geometry for the four-spoke specialization. -/
noncomputable section
namespace Graver.Midpoint

open MvPolynomial Matrix
variable {n : ℕ}

private def f (n : ℕ) : ℚ →+* FieldAt n :=
  (algebraMap (Poly n) (FieldAt n)).comp C

theorem charZero (n : ℕ) : CharZero (FieldAt n) := by
  constructor
  intro p q h
  apply (Nat.cast_injective (R := ℚ))
  apply (f n).injective
  simpa using h

attribute [local instance] charZero

theorem spatial_factor_ne_zero (n : ℕ) : (-2 : FieldAt n) ≠ 0 := by norm_num

theorem cofactor_factor_ne_zero (n : ℕ) : (4 : FieldAt n) ≠ 0 := by norm_num

def center (a b : Fin n) (i : Fin 3) : FieldAt n :=
  (pos a i + pos b i) / 2

def direction (a b t : Fin n) : Fin 3 → FieldAt n := center a b - pos t

def square {R : Type} [CommRing R] (w : Fin 3 → R) (k : Fin 3) : R :=
  if k = 0 then w 0 ^ 2 else if k = 1 then w 0 * w 1 else w 1 ^ 2

theorem spatial_opposite (a b : Fin n) : direction a b b = -direction a b a := by
  funext i
  simp only [direction,center,Pi.sub_apply,Pi.neg_apply]
  ring

theorem cofactor_opposite (a b : Fin n) :
    square (direction a b b) = square (direction a b a) := by
  rw [spatial_opposite]
  funext i
  simp [square]

theorem spatial_pair (a b : Fin n) :
    pos a - pos b = (-2 : FieldAt n) • direction a b a := by
  funext i
  simp only [direction,center,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem cofactor_pair (a b : Fin n) :
    square (pos a - pos b) = (4 : FieldAt n) • square (direction a b a) := by
  rw [spatial_pair]
  funext i
  simp only [square,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring


/-- Midpoint directions are polynomial because the denominator is a fixed rational. -/
private def polyDir (a b t : Fin n) (i : Fin 3) : Poly n :=
  (X (a,i) + X (b,i)) * C (2 : ℚ)⁻¹ - X (t,i)

private theorem mapDir (a b t : Fin n) (i : Fin 3) :
    algebraMap (Poly n) (FieldAt n) (polyDir a b t i) = direction a b t i := by
  have half : algebraMap (Poly n) (FieldAt n) (C (2 : ℚ)⁻¹) = (2 : FieldAt n)⁻¹ := by
    change f n (2 : ℚ)⁻¹ = (2 : FieldAt n)⁻¹
    rw [map_inv₀,map_ofNat]
  simp only [polyDir,map_sub,map_mul,map_add,half,direction,Pi.sub_apply,center,pos,div_eq_mul_inv]

private theorem mapSquare (a b t : Fin n) (i : Fin 3) :
    algebraMap (Poly n) (FieldAt n) (square (polyDir a b t) i) =
      square (direction a b t) i := by
  unfold square
  split_ifs <;> simp only [map_pow,map_mul,mapDir]

private theorem determinantTest (u v w : Fin 3 → Poly n) (p q r : Fin 3 → FieldAt n)
    (hu : ∀ i, algebraMap (Poly n) (FieldAt n) (u i) = p i)
    (hv : ∀ i, algebraMap (Poly n) (FieldAt n) (v i) = q i)
    (hw : ∀ i, algebraMap (Poly n) (FieldAt n) (w i) = r i)
    (x : Slot n → ℚ) (h : (eval x) (Matrix.of ![u,v,w]).det ≠ 0) :
    LinearIndependent (FieldAt n) ![p,q,r] := by
  let A := Matrix.of ![u,v,w]
  let g := algebraMap (Poly n) (FieldAt n)
  have mapped : (g.mapMatrix A).row = ![p,q,r] := by
    funext i j
    fin_cases i <;> simp [A,g,hu,hv,hw]
  rw [← mapped, Matrix.linearIndependent_rows_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det,isUnit_iff_ne_zero]
  intro he
  have hz : A.det = 0 := IsFractionRing.injective (Poly n) (FieldAt n) (he.trans (map_zero g).symm)
  exact h ((congrArg (eval x) hz).trans (map_zero _))


/-- A single rational configuration witnesses both determinants. Its
center is the origin and the three spatial directions are e₁, e₂ and
(1,1,1). Their planar projections have three distinct directions. -/
private def test (a b c : Fin n) (j : Slot n) : ℚ :=
  if j.1 = a then ![-1,0,0] j.2 else
  if j.1 = b then ![1,0,0] j.2 else
  if j.1 = c then ![0,-1,0] j.2 else -1

private theorem third {α : Type} (u v w : α) : ![u,v,w] 2 = w := rfl

theorem spatial_independent (a b c d : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    LinearIndependent (FieldAt n) ![direction a b a,direction a b c,direction a b d] := by
  apply determinantTest _ _ _ _ _ _ (mapDir a b a) (mapDir a b c) (mapDir a b d) (test a b c)
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, third]
  norm_num [third,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    polyDir,test,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]

theorem cofactor_independent (a b c d : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    LinearIndependent (FieldAt n)
      ![square (direction a b a),square (direction a b c),square (direction a b d)] := by
  apply determinantTest _ _ _ _ _ _
    (mapSquare a b a) (mapSquare a b c) (mapSquare a b d) (test a b c)
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, third]
  norm_num [third,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    square,polyDir,test,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]


end Graver.Midpoint

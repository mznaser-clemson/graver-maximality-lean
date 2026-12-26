import Graver.Motions
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Data.Real.Basic

/-! The ranks of the two matrices over the rational function field
agree with their ranks at every algebraically independent placement. -/
noncomputable section
namespace Graver.Placement
open Spokes One Zero Module Submodule
variable {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
  {p : Slot n → K}

theorem ranks (gen : AlgebraicIndependent ℚ p) (co : Bool) (A : Family (Edge n)) :
    rowRank K (testRow co p) A = rowRank (FieldAt n) (row co) A := by
  let ψ := algebraMap (Poly n) (FieldAt n)
  let φ := (MvPolynomial.aeval p : Poly n →ₐ[ℚ] K).toRingHom
  let x : Slot n → Poly n := MvPolynomial.X
  have inj : Function.Injective φ := gen
  have le := generic_bound (testRow co x) φ ψ (IsFractionRing.injective _ _) A
  have ge := generic_bound (testRow co x) ψ φ inj A
  have idp : φ ∘ x = p := by ext; simp [φ,x]
  simp only [eval_row,idp] at le ge
  exact le.antisymm ge

theorem spatial_rank (gen : AlgebraicIndependent ℚ p) (A : Family (Edge n)) :
    rowRank K (testRow false p) A = spatial n A := ranks gen false A

theorem cofactor_rank (gen : AlgebraicIndependent ℚ p) (A : Family (Edge n)) :
    rowRank K (testRow true p) A = cofactor n A := ranks gen true A

abbrev vel (p : Slot n → K) (A : Family (Edge n)) :=
  (rows K (testRow false p) A).dualAnnihilator

abbrev trivialVel (p : Slot n → K) (A T : Family (Edge n)) : Submodule K ↥(vel p A) :=
  (vel p T).comap (vel p A).subtype

abbrev tangent (p : Slot n → K) (A T : Family (Edge n)) :=
  modOut (K:=K) (V:=↥(vel p A)) (trivialVel p A T)

theorem tangent_dim (gen : AlgebraicIndependent ℚ p) {A T : Family (Edge n)} (sub : incl A T) :
    finrank K (tangent p A T) = finrank (FieldAt n) (Motions A T) := by
  let V := rows K (testRow false p) A
  let W := rows K (testRow false p) T
  have h : V ≤ W := rows_mono _ sub
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  let D := trivialVel p A T
  have c := Submodule.finrank_quotient_add_finrank (R:=K) (M:=↥(vel p A)) D
  have d : finrank K D = finrank K (vel p T) :=
    (Submodule.comapSubtypeEquivOfLe (dualAnnihilator_anti h)).finrank_eq
  change finrank K (tangent p A T) + finrank K D = finrank K (vel p A) at c
  change rowRank K (testRow false p) A + finrank K (vel p A) = _ at a
  change rowRank K (testRow false p) T + finrank K (vel p T) = _ at b
  rw [spatial_rank gen] at a b
  have := dimension sub
  omega
end Graver.Placement

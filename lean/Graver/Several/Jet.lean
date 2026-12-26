import Graver.Bridge.Augment
import Mathlib.Algebra.TrivSqZeroExt

/-! Rational differentiation on the symbolic generic framework.
A first-order substitution extends to the fraction field because
each denominator has nonzero constant part. -/
noncomputable section
namespace Graver.Several
open MvPolynomial TrivSqZeroExt
open scoped nonZeroDivisors

structure Diff (K : Type) [Field K] extends K →+ K where
  product : ∀ a b, toAddMonoidHom (a*b) = a * toAddMonoidHom b + b * toAddMonoidHom a

variable {n : ℕ}
set_option maxHeartbeats 700000

theorem differential (u : Slot n → FieldAt n) :
    ∃ D : Diff (FieldAt n), ∀ i j, D.toAddMonoidHom (pos i j) = u (i,j) := by
  let K := FieldAt n
  let Q := TrivSqZeroExt K K
  let g : Slot n → Q := fun t => (pos t.1 t.2,u t)
  let p : Poly n →ₐ[ℚ] Q := aeval g
  let a := fstHom ℚ K K
  have proj : a.comp p = IsScalarTower.toAlgHom ℚ (Poly n) K := by
    apply MvPolynomial.algHom_ext
    intro s
    rw [AlgHom.comp_apply,show p = aeval g from rfl,aeval_X]
    rfl
  have base (x : Poly n) : a (p x) = algebraMap (Poly n) K x :=
    DFunLike.congr_fun proj x
  have inv (y : (Poly n)⁰) : IsUnit (p.toRingHom y) := by
    rw [isUnit_iff_isUnit_fst]
    change IsUnit (a (p y))
    rw [base,isUnit_iff_ne_zero,Ne,IsFractionRing.to_map_eq_zero_iff]
    exact nonZeroDivisors.ne_zero y.property
  let J : K →+* Q := IsLocalization.lift inv
  have eq : a.toRingHom.comp J = RingHom.id K := by
    apply IsLocalization.ringHom_ext (Poly n)⁰
    apply RingHom.ext
    intro t
    change a (J (algebraMap (Poly n) K t)) = algebraMap (Poly n) K t
    rw [show J = IsLocalization.lift inv from rfl, IsLocalization.lift_eq]
    exact base t
  have left (x : K) : (J x).fst = x := DFunLike.congr_fun eq x
  let f : K →+ K := {
    toFun := fun x => (J x).snd
    map_add' := by intro x y; rw [map_add,snd_add]
    map_zero' := by rw [map_zero,snd_zero] }
  have prod (x y : K) : f (x*y) = x*f y + y*f x := by
    change (J (x*y)).snd = x*(J y).snd + y*(J x).snd
    rw [map_mul,snd_mul,left,left]
    change x * (J y).snd + (J x).snd * y = _
    rw [mul_comm _ y]
  refine ⟨⟨f,prod⟩, fun i j => ?_⟩
  change (J (algebraMap (Poly n) K (X (i,j)))).snd = _
  rw [show J = IsLocalization.lift inv from rfl,IsLocalization.lift_eq]
  change (aeval g (X (i,j))).snd = _
  rw [aeval_X]
  rfl

end Graver.Several

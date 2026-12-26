import Graver.Divisor.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Recover a local frame without choosing smooth polynomial factors

For K(z) = L(z) D(z), the formulas below recover a common scalar multiple
of D using only evaluations of K, additions and products. They require
no regularity assumption on the individual factors L or D.
-/
noncomputable section
namespace Graver.Divisor
open Matrix Graver.Deletion.Common

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def polar (K : V → Three) (v w : V) : Three := K (v+w) - K v - K w
def probe (K : V → Three) (e : V) (r u : Three) := r ⬝ᵥ (K e ×₃ u)
def weight (K : V → Three) (e f : V) (r : Three) := probe K e r (polar K e f)

/-- This expression is polynomial in the values of K at six points. -/
def recover (K : V → Three) (e f : V) (r : Three) (z : V) : Three :=
  weight K e f r ^ 2 • polar K e z -
    (weight K e f r * probe K e r (polar K f z) -
      probe K e r (K f) * probe K e r (polar K e z)) • K e

variable {K : V → Three} {L : V →ₗ[ℝ] ℝ} {D : V →ₗ[ℝ] Three}

private theorem polar_eq (h : ∀ z, K z = L z • D z) (e z : V) :
    polar K e z = L e • D z + L z • D e := by
  simp only [polar,h,map_add]
  module

private theorem probe_D (h : ∀ z, K z = L z • D z) (e : V) (r : Three) :
    probe K e r (D e) = 0 := by
  rw [probe,h,map_smul,LinearMap.smul_apply,cross_self,smul_zero,dotProduct_zero]

private theorem weight_eq (h : ∀ z, K z = L z • D z) (e f : V) (r : Three) :
    weight K e f r = L e * probe K e r (D f) := by
  have he := probe_D h e r
  unfold weight
  rw [polar_eq h]
  unfold probe at he ⊢
  rw [map_add,map_smul,map_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,
    he,smul_zero,add_zero,smul_eq_mul]

theorem recover_eq (h : ∀ z, K z = L z • D z) (e f : V) (r : Three) (z : V) :
    recover K e f r z = (weight K e f r ^ 2 * L e) • D z := by
  have h₁ : probe K e r (K f) = L f * probe K e r (D f) := by
    rw [h f,probe,map_smul,dotProduct_smul,smul_eq_mul]
    rfl
  have h₂ : probe K e r (polar K f z) =
      L f * probe K e r (D z) + L z * probe K e r (D f) := by
    rw [polar_eq h,probe,map_add,map_smul,map_smul,dotProduct_add,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    rfl
  have h₃ : probe K e r (polar K e z) = L e * probe K e r (D z) := weight_eq h _ _ _
  unfold recover
  rw [h₁,h₂,h₃,weight_eq h,polar_eq h,h e]
  module

/-- Choose the three fixed auxiliary arguments at a single base point.
The nonzero weight ensures recovery of a genuine tangent frame there. -/
theorem recovery_point (h : ∀ z, K z = L z • D z)
    (hn : ∃ z, K z ≠ 0) (hd : Function.Surjective D) :
    ∃ e f r, weight K e f r ^ 2 * L e ≠ 0 := by
  obtain ⟨e,he⟩ := hn
  have hl : L e ≠ 0 := fun hz => he (by rw [h,hz,zero_smul])
  obtain ⟨q,hq⟩ : ∃ q, K e ×₃ q ≠ 0 := by
    by_contra! hall
    have h₀ := hall ![1,0,0]
    have h₁ := hall ![0,1,0]
    simp [cross_apply,cons_eq_zero_iff] at h₀ h₁
    apply he
    funext i
    fin_cases i
    · exact h₁.2
    · exact h₀.2
    · exact h₀.1
  obtain ⟨f,hf⟩ := hd q
  refine ⟨e,f,K e ×₃ q,?_⟩
  rw [weight_eq h,hf,probe]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hl (mt dotProduct_self_eq_zero.mp hq))) hl

section Smooth
variable {x : Three}

theorem differentiable_cross {u v : Three → Three}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y => u y ×₃ v y) x := by
  have h := differentiableAt_pi.mp hu
  have k := differentiableAt_pi.mp hv
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp only [cross_apply] <;>
    first
    | exact ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
    | exact ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
    | exact ((h 0).mul (k 1)).sub ((h 1).mul (k 0))

theorem differentiable_dot {u v : Three → Three}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y => u y ⬝ᵥ v y) x := by
  have h := differentiableAt_pi.mp hu
  have k := differentiableAt_pi.mp hv
  simp only [vec3_dotProduct]
  exact (((h 0).mul (k 0)).add ((h 1).mul (k 1))).add ((h 2).mul (k 2))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- It suffices that K evaluate differentiably along differentiable
sections. In the application it is the cross product of test rows. -/
theorem differentiable_recover (F : Three → W → Three)
    (hF : ∀ z : Three → W, DifferentiableAt ℝ z x →
      DifferentiableAt ℝ (fun y => F y (z y)) x)
    (e f : W) (r : Three) {z : Three → W} (hz : DifferentiableAt ℝ z x) :
    DifferentiableAt ℝ (fun y => recover (F y) e f r (z y)) x := by
  have d (v : W) := hF (fun _ => v) (differentiableAt_const _)
  have dp (v : W) (z : Three → W) (hd : DifferentiableAt ℝ z x) :
      DifferentiableAt ℝ (fun y => polar (F y) v (z y)) x :=
    ((hF (fun y => v + z y) ((differentiableAt_const v).add hd)).sub (d v)).sub (hF z hd)
  have ds (u : Three → Three) (hu : DifferentiableAt ℝ u x) :
      DifferentiableAt ℝ (fun y => probe (F y) e r (u y)) x :=
    differentiable_dot (differentiableAt_const r) (differentiable_cross (d e) hu)
  have dw : DifferentiableAt ℝ (fun y => weight (F y) e f r) x :=
    ds _ (dp e (fun _ => f) (differentiableAt_const _))
  exact ((dw.pow 2).smul (dp e z hz)).sub
    (((dw.mul (ds _ (dp f z hz))).sub
      ((ds _ (d f)).mul (ds _ (dp e z hz)))).smul (d e))

end Smooth

end Graver.Divisor

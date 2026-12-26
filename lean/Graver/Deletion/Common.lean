import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! # Common-factor identities from Proposition 6.1

All vector equations below are over real three-space. The derivative
hypotheses are explicit. No smoothness or genericity is inferred from an
isolated set of velocity assignments. -/

namespace Graver.Deletion.Common
open Matrix

abbrev Three := Fin 3 → ℝ

/-- Polarization of the restored equation. -/
theorem alternating {V U W : Type*} [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
    [Module ℝ V] [Module ℝ U] [Module ℝ W]
    (D : V →ₗ[ℝ] U) (M : U →ₗ[ℝ] V →ₗ[ℝ] W)
    (he : ∀ z, M (D z) z = 0) (x y : V) :
    M (D x) y = -M (D y) x := by
  have h := he (x + y)
  simp only [map_add, LinearMap.add_apply, he, add_zero, zero_add] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The second parameter factors through D as soon as D is onto. -/
theorem kernel_descent {V U W : Type*} [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
    [Module ℝ V] [Module ℝ U] [Module ℝ W]
    (D : V →ₗ[ℝ] U) (M : U →ₗ[ℝ] V →ₗ[ℝ] W)
    (he : ∀ z, M (D z) z = 0) (hs : Function.Surjective D)
    (u : U) {x y : V} (h : D x = D y) : M u x = M u y := by
  obtain ⟨z,rfl⟩ := hs u
  rw [alternating D M he z x, alternating D M he z y, h]

private theorem coord (y : Three) :
    y 0 • (![1,0,0] : Three) + y 1 • (![0,1,0] : Three) + y 2 • (![0,0,1] : Three) = y := by
  funext i
  fin_cases i <;> simp

/-- Recover the linear factor B by lifting the three coordinate vectors
under D and evaluating the alternating map on cyclic pairs. -/
theorem cross_factor {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (D : V →ₗ[ℝ] Three) (M : Three →ₗ[ℝ] V →ₗ[ℝ] W)
    (he : ∀ z, M (D z) z = 0) (hs : Function.Surjective D) :
    ∃ B : Three →ₗ[ℝ] W, ∀ s z, M s z = B (s ×₃ D z) := by
  obtain ⟨x,hx⟩ := hs ![1,0,0]
  obtain ⟨y,hy⟩ := hs ![0,1,0]
  obtain ⟨t,ht⟩ := hs ![0,0,1]
  let B : Three →ₗ[ℝ] W := {
    toFun := fun p => p 0 • M (D y) t + p 1 • M (D t) x + p 2 • M (D x) y
    map_add' := by intros; simp only [Pi.add_apply]; module
    map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; module }
  refine ⟨B,?_⟩
  intro s z
  have h : ∀ p : Three, p 0 • D x + p 1 • D y + p 2 • D t = p := by
    intro p
    rw [hx,hy,ht,coord]
  have hz : D ((D z) 0 • x + (D z) 1 • y + (D z) 2 • t) = D z := by
    simp only [map_add,map_smul,h]
  rw [← kernel_descent D M he hs s hz]
  nth_rw 1 [← h s]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,he,
    alternating D M he t y, alternating D M he x t, alternating D M he y x]
  simp [B,cross_apply]
  module

/-- A linear kernel representative on the good set already yields the
global factorization. Spanning gives surjectivity. Two nonzero steps on
a line recover its quadratic coefficient, including at singular parameters. -/
theorem cross_factor_of_restorations {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (D : V →ₗ[ℝ] Three) (M : Three →ₗ[ℝ] V →ₗ[ℝ] W)
    (G : V → Prop) (g : V → Three)
    (hne : ∃ z, G z)
    (steps : ∀ z, G z → ∀ x, ∃ a b : ℝ,
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ G (z + a • x) ∧ G (z + b • x))
    (hspan : Submodule.span ℝ (g '' {z | G z}) = ⊤)
    (hline : ∀ z, G z → ∃ a : ℝ, a ≠ 0 ∧ g z = a • D z)
    (hkill : ∀ z, G z → M (g z) z = 0) :
    Function.Surjective D ∧ ∃ B : Three →ₗ[ℝ] W, ∀ s z, M s z = B (s ×₃ D z) := by
  have hs : Function.Surjective D := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨a,_,ha⟩ := hline z hz
    exact ⟨a • z, by rw [map_smul,ha]⟩
  have he : ∀ z, G z → M (D z) z = 0 := by
    intro z hz
    obtain ⟨a,ha,ha'⟩ := hline z hz
    have h := hkill z hz
    rw [ha',map_smul,LinearMap.smul_apply] at h
    exact (smul_eq_zero.mp h).resolve_left ha
  refine ⟨hs,cross_factor D M ?_ hs⟩
  intro x
  obtain ⟨z,hz⟩ := hne
  obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := steps z hz x
  have lin : ∀ t : ℝ, t ≠ 0 → G (z + t • x) →
      M (D z) x + M (D x) z + t • M (D x) x = 0 := by
    intro t ht ht'
    have h := he _ ht'
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,he z hz,
      zero_add] at h
    apply (smul_eq_zero.mp (show t • (M (D z) x + M (D x) z + t • M (D x) x) = 0
      from ?_)).resolve_left ht
    rw [← h]
    module
  have e := sub_eq_zero.mpr (add_left_cancel ((lin a ha ha').trans (lin b hb hb').symm))
  rw [← sub_smul] at e
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hab)

/-- Orthogonality for rank-one metrics implies velocity-kernel inclusion.
This is the algebraic implication after extending the metric identity. -/
theorem metric_kernel {S : Type*} (a c : S → Three)
    (ha : ∃ t, a t ≠ 0)
    (ho : ∀ s, a s = 0 → ∀ t q, (q ⬝ᵥ c s) * (q ⬝ᵥ a t) = 0)
    (s : S) (hs : a s = 0) : c s = 0 := by
  obtain ⟨t,ht⟩ := ha
  have ht' : a t ⬝ᵥ a t ≠ 0 := mt dotProduct_self_eq_zero.mp ht
  have h := (mul_eq_zero.mp (ho s hs t (a t))).resolve_right ht'
  have hsum := ho s hs t (a t + c s)
  rw [add_dotProduct, h, zero_add, add_dotProduct, dotProduct_comm (c s) (a t),
    h, add_zero] at hsum
  exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right ht')

/-- If three-space is spanned by the anchor images, the differentiated
equation tested there holds as a vector identity. -/
theorem anchors_detect {ι : Type*} (P : ι → Three)
    (hp : Submodule.span ℝ (Set.range P) = ⊤)
    (v : Three) (hv : ∀ i, v ⬝ᵥ P i = 0) : v = 0 := by
  have hz : ∀ w ∈ Submodule.span ℝ (Set.range P), v ⬝ᵥ w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hv i
    | zero => exact dotProduct_zero _
    | add x y _ _ h₁ h₂ => rw [dotProduct_add,h₁,h₂,zero_add]
    | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]
  exact dotProduct_self_eq_zero.mp (hz v (by rw [hp]; trivial))

/-- The first differential equation forces the velocity of the center to
vanish after application of Bᵀ. The proof polarizes the identity u × Cu = 0. -/
theorem center_zero (C : Three →ₗ[ℝ] Three)
    (he : ∀ u v, C u ×₃ v + u ×₃ C v = 0) : C = 0 := by
  have self : ∀ u, u ×₃ C u = 0 := by
    intro u
    apply dotProduct_self_eq_zero.mp
    let w := u ×₃ C u
    have h := congrArg (fun z : Three => u ⬝ᵥ z) (he u w)
    change u ⬝ᵥ (C u ×₃ w + u ×₃ C w) = u ⬝ᵥ 0 at h
    rw [dotProduct_add,dot_self_cross,add_zero,dotProduct_zero,
        ← triple_product_permutation w u (C u)] at h
    exact h
  have hx : ∀ u v, C u ×₃ v = 0 := by
    intro u v
    have h := self (u + v)
    simp only [map_add,LinearMap.add_apply,self,add_zero,zero_add] at h
    have e : u ×₃ C v = C u ×₃ v := by
      rw [eq_neg_of_add_eq_zero_right h,cross_anticomm]
    have ht := he u v
    rw [e, ← two_smul ℝ] at ht
    exact (smul_eq_zero.mp ht).resolve_left two_ne_zero
  apply LinearMap.ext
  intro u
  have h₀ := hx u ![1,0,0]
  have h₁ := hx u ![0,1,0]
  simp [cross_apply,cons_eq_zero_iff] at h₀ h₁
  funext i
  fin_cases i
  · exact h₁.2
  · exact h₀.2
  · exact h₀.1

/-- The constraint on a common coframe determined by the equation d²Y=0. -/
def IntegrableAt (T : Three → Three) (l Y : Three) (a : ℝ) : Prop :=
  ∀ h, (T h - l ×₃ h - a • h) ×₃ Y = 0

/-- Turn the expanded exterior-derivative equation into the common
coframe condition. The cross products of three coordinate pairs suffice. -/
theorem integrable_of_exterior (T : Three →ₗ[ℝ] Three) (l Y : Three) (a : ℝ)
    (he : ∀ u v : Three,
      ((l ⬝ᵥ u) • v - (l ⬝ᵥ v) • u + T (u ×₃ v)) ×₃ Y +
        a • (v ×₃ (u ×₃ Y) - u ×₃ (v ×₃ Y)) = 0) :
    IntegrableAt T l Y a := by
  have hx : ∀ u v : Three,
      (l ⬝ᵥ u) • v - (l ⬝ᵥ v) • u = -(l ×₃ (u ×₃ v)) := by
    intro u v
    funext i
    fin_cases i <;> simp [cross_apply,vec3_dotProduct] <;> ring
  let L := (crossProduct.flip Y).comp (T - crossProduct l - a • LinearMap.id)
  have hL : ∀ u v : Three, L (u ×₃ v) = 0 := by
    intro u v
    have h := he u v
    rw [hx,neg_add_eq_sub, ← neg_sub (u ×₃ (v ×₃ Y)) (v ×₃ (u ×₃ Y)), ← cross_cross,smul_neg,← sub_eq_add_neg] at h
    simpa only [L,LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul] using h
  have h₀ : L ![1,0,0] = 0 := by simpa [cross_apply] using hL ![0,1,0] ![0,0,1]
  have h₁ : L ![0,1,0] = 0 := by simpa [cross_apply] using hL ![0,0,1] ![1,0,0]
  have h₂ : L ![0,0,1] = 0 := by simpa [cross_apply] using hL ![1,0,0] ![0,1,0]
  intro t
  change L t = 0
  rw [← coord t]
  simp only [map_add,map_smul,h₀,h₁,h₂,smul_zero,add_zero]

/-- Restriction of the scalar quadratic h ↦ hᵀTh to the plane normal to Y. -/
theorem projected {T : Three → Three} {l Y : Three} {a : ℝ}
    (hy : Y ≠ 0) (hi : IntegrableAt T l Y a)
    (h : Three) (hp : h ⬝ᵥ Y = 0) :
    h ⬝ᵥ T h = a * (h ⬝ᵥ h) := by
  have e := cross_dot_cross h Y (T h - l ×₃ h - a • h) Y
  rw [hi h, dotProduct_zero, hp, zero_mul, sub_zero] at e
  have e' := (mul_eq_zero.mp e.symm).resolve_right (mt dotProduct_self_eq_zero.mp hy)
  rw [dotProduct_sub,dotProduct_sub,dot_cross_self,sub_zero,dotProduct_smul,
    smul_eq_mul] at e'
  exact sub_eq_zero.mp e'

/-- The two moving anchors necessarily rotate at equal speed when their
normal directions are independent. -/
theorem speeds_equal {T : Three → Three} {l k Y Z : Three} {a b : ℝ}
    (hy : Y ≠ 0) (hz : Z ≠ 0)
    (hi : IntegrableAt T l Y a) (hj : IntegrableAt T k Z b)
    (hn : Y ×₃ Z ≠ 0) : a = b := by
  have h₁ := projected hy hi (Y ×₃ Z) (by rw [dotProduct_comm,dot_self_cross])
  have h₂ := projected hz hj (Y ×₃ Z) (by rw [dotProduct_comm,dot_cross_self])
  exact mul_right_cancel₀ (mt dotProduct_self_eq_zero.mp hn) (h₁.symm.trans h₂)

/-- Every internal pair rate vanishes. Parallel normal directions need no
separate genericity hypothesis. -/
theorem pair_rate_zero {T : Three → Three} {l k Y Z : Three} {a b : ℝ}
    (hy : Y ≠ 0) (hz : Z ≠ 0)
    (hi : IntegrableAt T l Y a) (hj : IntegrableAt T k Z b)
    (u : Three) : (Y-Z) ⬝ᵥ (a • (u ×₃ Y) - b • (u ×₃ Z)) = 0 := by
  by_cases hn : Y ×₃ Z = 0
  · have hz' : Z ⬝ᵥ u ×₃ Y = 0 := by
      rw [triple_product_permutation Z u Y,hn,dotProduct_zero]
    have hy' : Y ⬝ᵥ u ×₃ Z = 0 := by
      rw [triple_product_permutation Y u Z,← cross_anticomm Y Z,hn,neg_zero,dotProduct_zero]
    simp only [dotProduct_sub,sub_dotProduct,dotProduct_smul,dot_cross_self,hz',hy',
      smul_zero,sub_zero]
  · rw [speeds_equal hy hz hi hj hn,← smul_sub,← map_sub,dotProduct_smul,
        dot_cross_self,smul_zero]

end Graver.Deletion.Common

import Graver.Divisor.Fiber
import Graver.Divisor.Rational

/-! # The common divisor obstruction at a single generic placement

Rationality of the original data along a chart lets us propagate only
the alternating identities, after clearing all denominators in the
recovery of the fields. No neighboring classification is assumed.
-/
noncomputable section
namespace Graver.Divisor
open Matrix Topology Filter Graver.Deletion.Common Graver.Deletion.Signed

variable {σ ι : Type*} {F : Three → σ → ℝ} {x : Three}

private theorem unit_exists {W : Type*} [AddCommGroup W] [Module ℝ W]
    (A : Four →ₗ[ℝ] W) (hne : ∃ z, A z ≠ 0) : ∃ i, A (Pi.single i 1) ≠ 0 := by
  classical
  obtain ⟨z,hz⟩ := hne
  by_contra! h
  have e : (∑ i, z i • (Pi.single i 1 : Four)) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  apply hz
  rw [← e,map_sum]
  simp [h]

/-- The auxiliary arguments in polynomial recovery can be chosen from
coordinate unit vectors and their sums. They introduce no new scalars
requiring an algebraic independence hypothesis. -/
theorem regular_recovery_point {K : Four → Three}
    {L : Four →ₗ[ℝ] ℝ} {D : Four →ₗ[ℝ] Three}
    (h : ∀ z, K z = L z • D z)
    (hn : ∃ z, K z ≠ 0) (hd : Function.Surjective D) :
    ∃ (e f : Four) (r : Three), weight K e f r ^ 2 * L e ≠ 0 ∧
      RegularVec F x (fun _ => e) ∧ RegularVec F x (fun _ => f) ∧
      RegularVec F x (fun _ => r) := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨i,hi⟩ := unit_exists L ⟨z,fun e => hz (by rw [h,e,zero_smul])⟩
  obtain ⟨j,hj⟩ := unit_exists D ⟨z,fun e => hz (by rw [h,e,smul_zero])⟩
  obtain ⟨e,he,hl,hd'⟩ : ∃ e, RegularVec F x (fun _ => e) ∧ L e ≠ 0 ∧ D e ≠ 0 := by
    by_cases h₁ : D (Pi.single i 1) = 0
    · by_cases h₂ : L (Pi.single j 1) = 0
      · exact ⟨_,(RegularVec.basis i).add (RegularVec.basis j),
          by rw [map_add,h₂,add_zero]; exact hi,by rw [map_add,h₁,zero_add]; exact hj⟩
      · exact ⟨_,RegularVec.basis j,h₂,hj⟩
    · exact ⟨_,RegularVec.basis i,hi,h₁⟩
  have hk : K e ≠ 0 := by rw [h]; exact smul_ne_zero hl hd'
  obtain ⟨u,hu⟩ : ∃ u, K e ×₃ D u ≠ 0 := by
    by_contra! hall
    have all (v : Three) : K e ×₃ v = 0 := by
      obtain ⟨t,rfl⟩ := hd v
      exact hall t
    have h₀ := all ![1,0,0]
    have h₁ := all ![0,1,0]
    simp [cross_apply,cons_eq_zero_iff] at h₀ h₁
    apply hk
    funext k
    fin_cases k
    · exact h₁.2
    · exact h₀.2
    · exact h₀.1
  obtain ⟨k,hk'⟩ := unit_exists ((crossProduct (K e)).comp D) ⟨u,hu⟩
  let f : Four := Pi.single k 1
  change K e ×₃ D f ≠ 0 at hk'
  obtain ⟨m,hm⟩ : ∃ m, (K e ×₃ D f) m ≠ 0 := by
    by_contra! heq
    exact hk' (funext heq)
  refine ⟨e,f,Pi.single m 1,?_,he,RegularVec.basis k,RegularVec.basis m⟩
  have hp : polar K e f = L e • D f + L f • D e := by
    simp only [polar,h,map_add]
    module
  have hzero : K e ×₃ D e = 0 := by
    rw [h,map_smul,LinearMap.smul_apply,cross_self,smul_zero]
  rw [weight,probe,hp,map_add,map_smul,map_smul,hzero,smul_zero,add_zero,
    dotProduct_smul,smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hl (by simpa using hm))) hl

/-- Coefficientwise rationality of a family of linear maps. -/
def RegularMap {I J : Type*} [DecidableEq I] (F : Three → σ → ℝ) (x : Three)
    (U : Three → (I → ℝ) →ₗ[ℝ] (J → ℝ)) : Prop :=
  ∀ j, RegularVec F x (fun y => U y (Pi.single j 1))

theorem RegularMap.apply {I J : Type*} [DecidableEq I] [Fintype I]
    {U : Three → (I → ℝ) →ₗ[ℝ] (J → ℝ)} (h : RegularMap F x U)
    {v : Three → I → ℝ} (hv : RegularVec F x v) :
    RegularVec F x (fun y => U y (v y)) := by
  have he (y : Three) : U y (v y) = ∑ i, v y i • U y (Pi.single i 1) := by
    have e : (∑ i, v y i • (Pi.single i 1 : I → ℝ)) = v y := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [← e]
    rw [map_sum]
    simp
  intro k
  simp only [he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Regular.sum _ (fun y i => v y i * U y (Pi.single i 1) k)
    (fun i => (hv i).mul (h i k))

theorem RegularVec.point {p : Three → Three} (hp : RegularVec F x p) :
    RegularVec F x (fun y => Graver.Divisor.point (p y)) := by
  intro k
  fin_cases k
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact Regular.one

private theorem propagate_augmented {u v p q : Three → Three}
    (gen : AlgebraicIndependent ℚ (F x)) (hp : RegularVec F x p) (hq : RegularVec F x q)
    (hu : RegularVec F x u) (hv : RegularVec F x v)
    (h : augmented (p x) (u x) = -augmented (q x) (v x)) :
    ∀ᶠ y in 𝓝 x, augmented (p y) (u y) = -augmented (q y) (v y) := by
  have h₁ := hu.propagate hv.neg gen (congrArg Prod.fst h)
  have h₂ := (hp.dot hu).neg.propagate (hq.dot hv).neg.neg gen (congrArg Prod.snd h)
  filter_upwards [h₁,h₂] with y a b using Prod.ext a b

/-- A single algebraically generic placement suffices. The chart labels,
the two test matrices, and physical velocities in the moving tangent
frame must be regular rational functions of the ambient placement. The
common factor and restored-rank hypotheses apply only at the base point. -/
theorem impossible_generic
    (gen : AlgebraicIndependent ℚ (F x))
    (dF : ∀ i, DifferentiableAt ℝ (fun y => F y i) x)
    {p : ι → Three → Three} (hp : ∀ i, RegularVec F x (p i))
    (hs : ∀ i, ContDiffAt ℝ 2 (p i) x)
    (E : Three → Three ≃ₗ[ℝ] Three)
    (he : ∀ z : Three → Three, DifferentiableAt ℝ z x →
      DifferentiableAt ℝ (fun y => E y (z y)) x)
    (hv : ∀ i, RegularMap F x (fun y =>
      (fderiv ℝ (p i) y).toLinearMap.comp (E y).toLinearMap))
    {a b : Test} {M : Form} (H : LocalData a b M p (E x) x)
    {A C : Three → Four →ₗ[ℝ] Three}
    (hA : RegularMap F x A) (hC : RegularMap F x C)
    (ea : ∀ z, A x z = evaluate a z) (ec : ∀ z, C x z = evaluate b z) : False := by
  obtain ⟨D,B,t,L,h,hK,hne⟩ := H.factor
  let K := fun y z => A y z ×₃ C y z
  have Kx : K x = minors a b := funext fun z => by simp [K,ea,ec,minors]
  obtain ⟨e,f,r,hw,re,rf,rr⟩ := regular_recovery_point (F:=F) (x:=x) hK hne h.onto
  let U := fun i y => recover (K y) e f r (point (p i y))
  let X := fun i y => E y (U i y)
  have hreg (i) : RegularVec F x (U i) :=
    RegularVec.recovery (K:=K) (fun _ hz => (hA.apply hz).cross (hC.apply hz))
      re rf rr (hp i).point
  have hd (i) : DifferentiableAt ℝ (X i) x := he _ ((hreg i).differentiable dF)
  have hu (i j) : RegularVec F x (velocity (p i) (X j)) :=
    (hv i).apply (hreg j)
  apply impossible_chart h p X (E x) hs hd _ hw
  · intro i
    dsimp only [X,U]
    rw [Kx,recover_eq hK,map_smul]
  · exact fun i j s => H.represents i s (p j x)
  · intro i j
    apply propagate_augmented gen (hp i) (hp j) (hu i j) (hu j i)
    dsimp only [velocity,X,U]
    rw [Kx]
    exact H.alternating e f r i j

end Graver.Divisor

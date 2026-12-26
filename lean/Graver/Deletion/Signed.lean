import Graver.Deletion.Common
import Graver.Deletion.Minors
import Graver.Deletion.Kernel

/-! # From the signed maximal minors to the restored kernel map

A common homogeneous linear factor cuts out a hyperplane on which the
cross product of the two test rows vanishes. Polarizing transverse to
that hyperplane constructs the linear quotient directly. -/

namespace Graver.Deletion.Signed
open Matrix MvPolynomial Common

variable {σ V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A homogeneous polynomial of degree one evaluates as a linear map. -/
theorem linear_eval (p : MvPolynomial σ ℝ) (h : p.IsHomogeneous 1) :
    ∃ L : (σ → ℝ) →ₗ[ℝ] ℝ, ∀ z, L z = eval z p := by
  classical
  have mono : ∀ m ∈ p.support, ∃ i, m = Finsupp.single i 1 := by
    intro m hm
    have hd : m.degree = 1 := by
      rw [Finsupp.degree_eq_weight_one]
      exact h (mem_support_iff.mp hm)
    have hc : m.toMultiset.card = 1 := by rw [Finsupp.card_toMultiset]; exact hd
    obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp hc
    refine ⟨i,?_⟩
    have ht : m.toMultiset = (Finsupp.single i 1).toMultiset := by simp [hi]
    simpa using congrArg Multiset.toFinsupp ht
  refine ⟨{ toFun := fun z => eval z p
            map_add' := ?_
            map_smul' := ?_ }, fun z => rfl⟩
  · intro x y
    rw [as_sum p,map_sum,map_sum,map_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨i,rfl⟩ := mono m hm
    rw [← C_mul_X_eq_monomial]
    simp [mul_add]
  · intro a x
    rw [as_sum p,map_sum,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨i,rfl⟩ := mono m hm
    rw [← C_mul_X_eq_monomial]
    simp [mul_left_comm]

/-- Division by the linear form L via one lift of 1. -/
theorem factor_on_hyperplane (A B : V →ₗ[ℝ] Three) (L : V →ₗ[ℝ] ℝ)
    (hn : ∃ z, L z ≠ 0)
    (hz : ∀ z, L z = 0 → A z ×₃ B z = 0) :
    ∃ D : V →ₗ[ℝ] Three, ∀ z, A z ×₃ B z = L z • D z := by
  obtain ⟨y,hy⟩ := hn
  let e := (L y)⁻¹ • y
  have he : L e = 1 := by rw [show e = _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hy]
  let D : V →ₗ[ℝ] Three :=
    (crossProduct.flip (B e)).comp A + (crossProduct (A e)).comp B -
      L.smulRight (A e ×₃ B e)
  refine ⟨D,?_⟩
  intro z
  have h := hz (z - L z • e) (by rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self])
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at h
  change A z ×₃ B z = L z • (A z ×₃ B e + A e ×₃ B z - L z • (A e ×₃ B e))
  apply sub_eq_zero.mp
  rw [← h]
  module

private theorem triple (a b c : Three) :
    a ×₃ (b ×₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  funext i
  fin_cases i <;> simp [cross_apply,vec3_dotProduct] <;> ring

/-- The signed minor vector spans the common kernel of independent rows. -/
theorem kernel_line (a b s : Three) (h : a ×₃ b ≠ 0)
    (ha : a ⬝ᵥ s = 0) (hb : b ⬝ᵥ s = 0) (hs : s ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ s = r • (a ×₃ b) := by
  let u := a ×₃ b
  have hu : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.mp h
  have hx : s ×₃ u = 0 := by
    dsimp [u]
    rw [triple,dotProduct_comm s,dotProduct_comm s,ha,hb,zero_smul,zero_smul,sub_zero]
  have he := triple u s u
  rw [hx,map_zero] at he
  have he' : s = ((u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ s)) • u := by
    rw [MulAction.mul_smul,← sub_eq_zero.mp he.symm,inv_smul_smul₀ hu]
  exact ⟨_,fun hz => hs (by rw [he',hz,zero_smul]),he'⟩


abbrev Row (σ : Type*) := Fin 3 → MvPolynomial σ ℝ
noncomputable def evaluate (a : Row σ) (z : σ → ℝ) : Three :=
  fun i => eval z (a i)

private theorem row_map {a : Row σ} (ha : ∀ i, (a i).IsHomogeneous 1) :
    ∃ A : (σ → ℝ) →ₗ[ℝ] Three, ∀ z, A z = evaluate a z := by
  choose L hL using fun i => linear_eval (a i) (ha i)
  exact ⟨LinearMap.pi L, fun z => funext fun i => hL i z⟩

/-- The common linear divisor of the maximal minors produces a single
linear D representing all the good kernel lines. -/
theorem proportionality (a b : Row σ) (p : MvPolynomial σ ℝ)
    (ha : ∀ i, (a i).IsHomogeneous 1) (hb : ∀ i, (b i).IsHomogeneous 1)
    (hp : p.IsHomogeneous 1)
    (hdiv : ∀ i j, p ∣ Minors.minor a b i j)
    (G : (σ → ℝ) → Prop) (g : (σ → ℝ) → Three) (hne : ∃ z, G z)
    (hind : ∀ z, G z → LinearIndependent ℝ ![evaluate a z,evaluate b z])
    (hker : ∀ z, G z → evaluate a z ⬝ᵥ g z = 0 ∧ evaluate b z ⬝ᵥ g z = 0)
    (hn : ∀ z, G z → g z ≠ 0) :
    ∃ D : (σ → ℝ) →ₗ[ℝ] Three, ∀ z, G z → ∃ r : ℝ, r ≠ 0 ∧ g z = r • D z := by
  obtain ⟨A,hA⟩ := row_map ha
  obtain ⟨B,hB⟩ := row_map hb
  obtain ⟨L,hL⟩ := linear_eval p hp
  have hz : ∀ z, L z = 0 → A z ×₃ B z = 0 := by
    intro z hz
    have hs : ∀ i j, evaluate a z i * evaluate b z j -
        evaluate a z j * evaluate b z i = 0 := by
      intro i j
      obtain ⟨u,hu⟩ := hdiv i j
      have e := congrArg (eval z) hu
      simpa only [Minors.minor,map_sub,map_mul,← hL,hz,zero_mul] using e
    rw [hA,hB,cross_apply]
    simp only [hs,cons_eq_zero_iff]
    simp
  have hcross : ∀ z, G z → A z ×₃ B z ≠ 0 := by
    intro z h
    rw [hA,hB]
    exact crossProduct_ne_zero_iff_linearIndependent.mpr (hind z h)
  have hpn : ∀ z, G z → L z ≠ 0 := fun z h e => hcross z h (hz z e)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨D,hD⟩ := factor_on_hyperplane A B L ⟨x,hpn x hx⟩ hz
  refine ⟨D,?_⟩
  intro z h
  obtain ⟨hk,hk'⟩ := hker z h
  obtain ⟨r,hr,e⟩ := kernel_line (A z) (B z) (g z) (hcross z h)
    (by rw [hA]; exact hk) (by rw [hB]; exact hk') (hn z h)
  exact ⟨r * L z,mul_ne_zero hr (hpn z h),by rw [MulAction.mul_smul,← hD,e]⟩

/-- Combined restored-rank, signed-minor and alternating-map argument.
The two independent test rows are homogeneous linear. No global
polynomial identity for the restored equation is needed as input. -/
theorem restored_factorization (a b : Row σ) (p : MvPolynomial σ ℝ)
    (ha : ∀ i, (a i).IsHomogeneous 1) (hb : ∀ i, (b i).IsHomogeneous 1)
    (hp : p.IsHomogeneous 1)
    (hdiv : ∀ i j, p ∣ Minors.minor a b i j)
    (G : (σ → ℝ) → Prop) (g : (σ → ℝ) → Three) (hg : GoodParameters ℝ G)
    (hind : ∀ z, G z → LinearIndependent ℝ ![evaluate a z,evaluate b z])
    (hker : ∀ z, G z → evaluate a z ⬝ᵥ g z = 0 ∧ evaluate b z ⬝ᵥ g z = 0)
    (M : Three →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ)
    (hkill : ∀ z, G z → M (g z) z = 0)
    (hsym : ∀ z, G z → 3 ≤ Module.finrank ℝ (LinearMap.range (M (g z) + (M (g z)).flip))) :
    ∃ D : (σ → ℝ) →ₗ[ℝ] Three, Function.Surjective D ∧
      (∀ z, G z → ∃ r : ℝ, r ≠ 0 ∧ g z = r • D z) ∧
      ∃ B : Three →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ, ∀ s z, M s z = B (s ×₃ D z) := by
  have R : Restoration G g M :=
    ⟨hg,hkill,fun z hz => not_line_of_sym_rank _ (hsym z hz)⟩
  have hd : Module.finrank ℝ Three = 2 + 1 := by simp [Three]
  obtain ⟨_,hspan⟩ := small_loss R 2 hd le_rfl
  obtain ⟨D,hD⟩ := proportionality a b p ha hb hp hdiv G g hg.inhabited hind hker
    (fun _ hz => R.nonzero hz)
  obtain ⟨hs,hB⟩ := cross_factor_of_restorations D M G g hg.inhabited hg.steps hspan hD hkill
  exact ⟨D,hs,hD,hB⟩

end Graver.Deletion.Signed

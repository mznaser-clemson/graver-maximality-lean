import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The dimension reduction at the beginning of Proposition 6.1

This file works at the level of the restored kernel equations. It gives a
direct two-point perturbation argument rather than using polynomial gcd's.
The hypotheses on which points are good are explicit. In particular the
origin need not be good, and no assumption is made about singular tests.
-/

namespace Graver.Deletion
open Module Submodule
variable {K V S W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S] [AddCommGroup W] [Module K W]

/-- A homogeneous parameter domain on which a nonempty open set of
restorations is available. Only two distinct, nonzero steps per line are needed. -/
structure GoodParameters (K : Type*) [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (G : V → Prop) : Prop where
  inhabited : ∃ z, G z
  steps : ∀ z, G z → ∀ x, ∃ a b : K,
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ G (z + a • x) ∧ G (z + b • x)

/-- The rank-three test in the paper implies the interpolation map
cannot have its image in any one line. -/
theorem not_line_of_sym_rank (B : V →ₗ[K] V →ₗ[K] K)
    (hrank : 3 ≤ finrank K (LinearMap.range (B + B.flip)))
    (l : V →ₗ[K] K) : ∃ x, ∀ c : K, B x ≠ c • l := by
  classical
  by_contra! h
  obtain ⟨y, hy⟩ : ∃ y, l y ≠ 0 := by
    by_contra! hl
    have hb : B = 0 := by
      ext x y
      obtain ⟨c,hc⟩ := h x
      simp [hc, hl]
    have hz : B.flip = 0 := by ext; simp [hb]
    rw [hz,hb,add_zero,LinearMap.range_zero,finrank_bot] at hrank
    contradiction
  have inc : LinearMap.range (B + B.flip) ≤
      span K ({l, B.flip y} : Set (V →ₗ[K] K)) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,hc⟩ := h x
    refine mem_span_pair.mpr ⟨c, l x / l y, ?_⟩
    ext u
    obtain ⟨d,hd⟩ := h u
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply, hc, hd,
      smul_eq_mul]
    rw [← mul_assoc, mul_comm (l x / l y) d, mul_assoc, div_mul_cancel₀ _ hy]
  have small : finrank K (span K ({l, B.flip y} : Set (V →ₗ[K] K))) ≤ 2 := by
    rw [span_insert]
    apply (finrank_add_le_finrank_add_finrank _ _).trans
    exact Nat.add_le_add (finrank_span_le_card ({l} : Set (V →ₗ[K] K)))
      (finrank_span_le_card ({B.flip y} : Set (V →ₗ[K] K)))
  haveI : FiniteDimensional K (span K ({l, B.flip y} : Set (V →ₗ[K] K))) := by
    rw [span_insert]; infer_instance
  exact (by decide : ¬3 ≤ 2) (hrank.trans ((Submodule.finrank_mono inc).trans small))

section Perturbation
variable {G : V → Prop} {g : V → S} {M : S →ₗ[K] V →ₗ[K] W}

/-- At a good parameter the interpolant kills that parameter, but has
at least two independent image directions. -/
structure Restoration (G : V → Prop) (g : V → S)
    (M : S →ₗ[K] V →ₗ[K] W) : Prop where
  good : GoodParameters K G
  kills : ∀ z, G z → M (g z) z = 0
  large : ∀ z, G z → ∀ l : W, ∃ x, ∀ c : K, M (g z) x ≠ c • l

theorem Restoration.nonzero (R : Restoration G g M) {z} (hz : G z) : g z ≠ 0 := by
  obtain ⟨x,hx⟩ := R.large z hz 0
  intro h
  exact hx 0 (by simp [h])

private theorem compare_step (R : Restoration G g M)
    {z y x : V} {a : K} (hy : G y) (ha : a ≠ 0) (hstep : G (y + a • x))
    (hn : M (g y) x ≠ 0)
    (hm : g (y + a • x) ∈ span K ({g z, g y} : Set S)) :
    ∃ c : K, M (g z) y + a • M (g z) x = c • M (g y) x := by
  obtain ⟨u,v,h⟩ := mem_span_pair.mp hm
  have he := R.kills _ hstep
  rw [← h] at he
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    R.kills y hy,zero_add] at he
  have he' : u • (M (g z) y + a • M (g z) x) + v • a • M (g y) x = 0 := by
    rw [← he]
    module
  clear he
  rename' he' => he
  have hu : u ≠ 0 := by
    intro hu
    rw [hu,zero_smul,zero_add] at he
    have hv := (smul_eq_zero.mp he).resolve_right (smul_ne_zero ha hn)
    exact R.nonzero hstep (by rw [← h, hu, hv]; simp)
  refine ⟨u⁻¹ * -(v * a), ?_⟩
  rw [mul_smul, neg_smul, mul_smul, ← eq_neg_of_add_eq_zero_left he,
    inv_smul_smul₀ hu]

/-- Three independent good motions exist, even without the test-map
description of the kernel. -/
theorem independent_restorations (R : Restoration G g M) :
    ∃ z y t, G z ∧ G y ∧ G t ∧ g z ≠ 0 ∧
      g y ∉ span K ({g z} : Set S) ∧ g t ∉ span K ({g z, g y} : Set S) := by
  classical
  obtain ⟨z,hz⟩ := R.good.inhabited
  obtain ⟨x₀,hx₀⟩ := R.large z hz 0
  obtain ⟨a₀,_,ha₀,_,_,hy,_⟩ := R.good.steps z hz x₀
  let y := z + a₀ • x₀
  have hl : M (g z) y ≠ 0 := by
    dsimp [y]
    rw [map_add, R.kills z hz, zero_add, map_smul]
    exact smul_ne_zero ha₀ (by simpa using hx₀ 0)
  have hi : g y ∉ span K ({g z} : Set S) := by
    intro h
    obtain ⟨c,hc⟩ := mem_span_singleton.mp h
    have e := R.kills y hy
    rw [← hc,map_smul,LinearMap.smul_apply] at e
    have eq := (smul_eq_zero.mp e).resolve_right hl
    exact R.nonzero hy (by rw [← hc,eq,zero_smul])
  obtain ⟨x,hx⟩ := R.large y hy (M (g z) y)
  have hn : M (g y) x ≠ 0 := by simpa using hx 0
  obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := R.good.steps y hy x
  by_cases hma : g (y + a • x) ∈ span K ({g z, g y} : Set S)
  · by_cases hmb : g (y + b • x) ∈ span K ({g z, g y} : Set S)
    · obtain ⟨c,hc⟩ := compare_step R hy ha ha' hn hma
      obtain ⟨d,hd⟩ := compare_step R hy hb hb' hn hmb
      have eq : (b-a) • M (g z) y = (b*c-a*d) • M (g y) x := by
        calc
          _ = b • (M (g z) y + a • M (g z) x) -
              a • (M (g z) y + b • M (g z) x) := by module
          _ = _ := by rw [hc,hd]; module
      have hcd : b*c-a*d ≠ 0 := by
        intro h
        rw [h,zero_smul] at eq
        exact smul_ne_zero (sub_ne_zero.mpr hab.symm) hl eq
      exfalso
      apply hx ((b*c-a*d)⁻¹ * (b-a))
      rw [mul_smul, eq, inv_smul_smul₀ hcd]
    · exact ⟨z,y,_,hz,hy,hb',R.nonzero hz,hi,hmb⟩
  · exact ⟨z,y,_,hz,hy,ha',R.nonzero hz,hi,hma⟩

variable [FiniteDimensional K S]

theorem span_restorations_ge_three (R : Restoration G g M) :
    3 ≤ finrank K (span K (g '' {z | G z})) := by
  obtain ⟨z,y,t,hz,hy,ht,hz',hi,hj⟩ := independent_restorations R
  have h₁ : span K ({g z} : Set S) < span K ({g z,g y} : Set S) :=
    lt_of_le_of_ne (span_mono (by simp)) (by
      intro e
      apply hi
      rw [e]
      exact subset_span (by simp))
  have h₂ : span K ({g z,g y} : Set S) < span K (g '' {z | G z}) := by
    have inc : ({g z, g y} : Set S) ⊆ g '' {z | G z} := by
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
      exact ⟨⟨z,hz,rfl⟩,⟨y,hy,rfl⟩⟩
    apply lt_of_le_of_ne (span_mono inc)
    intro e
    apply hj
    rw [e]
    exact subset_span ⟨t,ht,rfl⟩
  have a := finrank_lt_finrank_of_lt h₁
  have b := finrank_lt_finrank_of_lt h₂
  rw [finrank_span_singleton hz'] at a
  omega

/-- If the deletion loss equals three plus k and k ≤ 2, the parameter
motions span S and exactly two additional tests are needed. -/
theorem small_loss (R : Restoration G g M) (k : ℕ)
    (hd : finrank K S = k + 1) (hk : k ≤ 2) :
    k = 2 ∧ span K (g '' {z | G z}) = ⊤ := by
  have h := span_restorations_ge_three R
  have hm := Submodule.finrank_le (span K (g '' {z | G z}))
  refine ⟨by omega, ?_⟩
  by_contra hne
  have hlt := Submodule.finrank_lt hne
  omega
end Perturbation
/-- For nonempty open sets of real parameters, the perturbations used in
the dimension argument are automatic. -/
theorem open_parameters {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [ContinuousAdd U] [ContinuousSMul ℝ U] (G : U → Prop)
    (hne : ∃ z, G z) (ho : IsOpen {z | G z}) : GoodParameters ℝ G := by
  refine ⟨hne, ?_⟩
  intro z hz x
  have h : Continuous (fun t : ℝ => z + t • x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hg : ∀ᶠ t : ℝ in nhds 0, G (z + t • x) :=
    (ho.preimage h).mem_nhds (by simpa using hz)
  obtain ⟨a,ha,ha'⟩ := hg.exists_lt
  obtain ⟨b,hb,hb'⟩ := hg.exists_gt
  exact ⟨a,b,ha.ne,hb.ne',(ha.trans hb).ne,ha',hb'⟩

/-- Every test nonzero at good parameters and killing the restored
motion has rank at least two once the motions span. -/
theorem test_rank [FiniteDimensional K V] {G : V → Prop} {g : V → S}
    (hg : ∃ z, G z) (hspan : span K (g '' {z | G z}) = ⊤)
    (T : V →ₗ[K] S →ₗ[K] K)
    (hn : ∀ z, G z → T z ≠ 0) (hk : ∀ z, G z → T z (g z) = 0) :
    2 ≤ finrank K (LinearMap.range T) := by
  by_contra! h
  obtain ⟨z,hz⟩ := hg
  have he : span K ({T z} : Set (S →ₗ[K] K)) = LinearMap.range T := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (span_singleton_le_iff_mem _ _).mpr ⟨z,rfl⟩
    · rw [finrank_span_singleton (hn z hz)]
      omega
  have hp : span K (g '' {y | G y}) ≤ LinearMap.ker (T z) := by
    apply span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨c,hc⟩ := mem_span_singleton.mp (show T y ∈
      span K ({T z} : Set (S →ₗ[K] K)) by rw [he]; exact ⟨y,rfl⟩)
    have hc' : c ≠ 0 := by
      intro e
      exact hn y hy (by rw [← hc,e,zero_smul])
    have hh := hk y hy
    rw [← hc,LinearMap.smul_apply] at hh
    exact (smul_eq_zero.mp hh).resolve_left hc'
  rw [hspan,top_le_iff,LinearMap.ker_eq_top] at hp
  exact hn z hz hp

/-- From the two restored equations and the dimension formula, any
loss of at most five gives k = 2, spanning motions and full lower
bounds on the ranks of both tests. -/
theorem rank_reduction [FiniteDimensional K S] [FiniteDimensional K V]
    {G : V → Prop} {g : V → S} (hg : GoodParameters K G)
    (M : S →ₗ[K] V →ₗ[K] V →ₗ[K] K)
    (hkill : ∀ z, G z → M (g z) z = 0)
    (hsym : ∀ z, G z → 3 ≤ finrank K (LinearMap.range (M (g z) + (M (g z)).flip)))
    (k : ℕ) (hd : finrank K S = k + 1) (hk : k ≤ 2) :
    k = 2 ∧ span K (g '' {z | G z}) = ⊤ ∧
      ∀ T : V →ₗ[K] S →ₗ[K] K, (∀ z, G z → T z ≠ 0) →
        (∀ z, G z → T z (g z) = 0) → 2 ≤ finrank K (LinearMap.range T) := by
  have R : Restoration G g M := ⟨hg,hkill,fun z hz => not_line_of_sym_rank _ (hsym z hz)⟩
  obtain ⟨h₂,hsp⟩ := small_loss R k hd hk
  exact ⟨h₂,hsp,test_rank hg.inhabited hsp⟩

/-- A bilinear form vanishing on a hyperplane square has rank at most
two. Restrict its first slot and bound the image by the annihilator. -/
theorem rank_le_of_zero_square [FiniteDimensional K V]
    (B : V →ₗ[K] V →ₗ[K] K)
    (P : Submodule K V) (hd : finrank K V ≤ finrank K P + 1)
    (hz : ∀ x ∈ P, ∀ y ∈ P, B x y = 0) : finrank K (LinearMap.range B) ≤ 2 := by
  let C := B.comp P.subtype
  have inc : LinearMap.range C ≤ P.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (hz x x.property)
  let L : LinearMap.ker C →ₗ[K] LinearMap.ker B :=
    (P.subtype.comp (LinearMap.ker C).subtype).codRestrict _ (fun x => x.property)
  have hi : Function.Injective L := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker B => (z : V)) h))
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  have h₂ := Submodule.finrank_mono inc
  have h₃ := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  have h₃' : finrank K P + finrank K (LinearMap.range C) ≤ finrank K V :=
    (Nat.add_le_add_left h₂ (finrank K P)).trans_eq h₃
  have h₄ := B.finrank_range_add_finrank_ker
  have h₅ := C.finrank_range_add_finrank_ker
  omega

/-- At restored rank at least three, the diagonal equations and zero
mutual rates on any generating set of a hyperplane are contradictory. -/
theorem impossible_zero_rates [FiniteDimensional K V] {ι : Type*}
    (B : V →ₗ[K] V →ₗ[K] K) (p : ι → V)
    (hrank : 3 ≤ finrank K (LinearMap.range (B + B.flip)))
    (hd : finrank K V ≤ finrank K (span K (Set.range p)) + 1)
    (hdiag : ∀ i, B (p i) (p i) = 0)
    (hrates : ∀ i j, B (p i - p j) (p i - p j) = 0) : False := by
  have hgen : ∀ i j, (B + B.flip) (p i) (p j) = 0 := by
    intro i j
    have he := hrates i j
    simp only [map_sub,LinearMap.sub_apply,hdiag,zero_sub,sub_zero] at he
    exact add_eq_zero_iff_eq_neg.mpr (sub_eq_zero.mp he).symm
  let P := span K (Set.range p)
  have hh : ∀ i, P ≤ LinearMap.ker ((B + B.flip) (p i)) := by
    intro i
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hgen i j
  have hp : ∀ x ∈ P, ∀ y ∈ P, (B + B.flip) x y = 0 := by
    intro x hx y hy
    have hi : P ≤ LinearMap.ker ((B + B.flip).flip y) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hh i hy
    exact hi hx
  have h := rank_le_of_zero_square _ P hd hp
  omega

end Graver.Deletion

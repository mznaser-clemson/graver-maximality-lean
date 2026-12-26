import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-! # The nonbipartite rank bound at the end of Section 5

An isotropic configuration for a form of rank at most two admits
a two-coloring of its nonzero pair graph. One nonzero pair gives
the coordinates of every row. No field extension is needed.
-/
namespace Graver.Divisor
open Module Submodule

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

/-- Two mutually nonorthogonal isotropic vectors span the row space
when the rank is at most two. -/
theorem isotropic_span (Q : V →ₗ[K] V →ₗ[K] K)
    (sym : ∀ x y, Q x y = Q y x)
    (small : finrank K (LinearMap.range Q) ≤ 2)
    {a b : V} (ha : Q a a = 0) (hab : Q a b ≠ 0) :
    LinearMap.range Q = span K ({Q a,Q b} : Set (V →ₗ[K] K)) := by
  have hqa : Q a ≠ 0 := fun h => hab (by rw [h]; rfl)
  have hi : span K ({Q a} : Set (V →ₗ[K] K)) < span K {Q a,Q b} := by
    apply lt_of_le_of_ne (span_mono (by simp))
    intro h
    obtain ⟨c,hc⟩ := mem_span_singleton.mp
      (show Q b ∈ span K {Q a} by rw [h]; exact subset_span (by simp))
    exact hab (by rw [sym,← hc,LinearMap.smul_apply,ha,smul_zero])
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ (rfl|h)
    · exact ⟨_,rfl⟩
    · rw [Set.mem_singleton_iff] at h
      exact ⟨_,h.symm⟩
  · have h := finrank_lt_finrank_of_lt hi
    rw [finrank_span_singleton hqa] at h
    omega

/-- The two evaluations give a formula valid on all ambient vectors. -/
theorem pair_formula (Q : V →ₗ[K] V →ₗ[K] K)
    (sym : ∀ x y, Q x y = Q y x)
    (small : finrank K (LinearMap.range Q) ≤ 2)
    {a b : V} (ha : Q a a = 0) (hb : Q b b = 0) (hab : Q a b ≠ 0)
    (x y : V) :
    Q a b * Q x y = Q x b * Q a y + Q x a * Q b y := by
  have hm : Q x ∈ span K ({Q a,Q b} : Set (V →ₗ[K] K)) := by
    rw [← isotropic_span Q sym small ha hab]
    exact ⟨x,rfl⟩
  obtain ⟨c,d,hd⟩ := mem_span_pair.mp hm
  rw [← hd]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,ha,hb,sym b a,smul_eq_mul]
  ring

/-- Direct two-coloring in every field of characteristic other than two.
Vectors in the radical may be assigned either color. -/
theorem isotropic_bipartite [NeZero (2 : K)] (Q : V →ₗ[K] V →ₗ[K] K)
    (sym : ∀ x y, Q x y = Q y x) (P : ι → V) (iso : ∀ i, Q (P i) (P i) = 0)
    (small : finrank K (LinearMap.range Q) ≤ 2) :
    ∃ color : ι → Bool, ∀ i j, Q (P i) (P j) ≠ 0 → color i ≠ color j := by
  classical
  by_cases h : ∃ i j, Q (P i) (P j) ≠ 0
  · obtain ⟨a,b,hab⟩ := h
    have hf := pair_formula Q sym small (iso a) (iso b) hab
    have dichotomy (i) : Q (P i) (P a) = 0 ∨ Q (P i) (P b) = 0 := by
      have e := hf (P i) (P i)
      rw [iso,mul_zero,sym (P a) (P i),sym (P b) (P i)] at e
      have hx : 2 * (Q (P i) (P a) * Q (P i) (P b)) = 0 := by
        rw [e]
        ring
      exact mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (NeZero.ne _))
    refine ⟨fun i => decide (Q (P i) (P a) = 0),?_⟩
    intro i j hij he
    apply hij
    apply (mul_eq_zero.mp (show Q (P a) (P b) * Q (P i) (P j) = 0 from ?_)).resolve_left hab
    rw [hf,sym (P a) (P j),sym (P b) (P j)]
    by_cases hi : Q (P i) (P a) = 0
    · have hj : Q (P j) (P a) = 0 := by simpa [hi] using he
      rw [hj,hi,zero_mul,mul_zero,zero_add]
    · have hj : Q (P j) (P a) ≠ 0 := by simpa [hi] using he
      rw [(dichotomy i).resolve_left hi,(dichotomy j).resolve_left hj,
        zero_mul,mul_zero,zero_add]
  · exact ⟨fun _ => false,fun i j hij => (h ⟨i,j,hij⟩).elim⟩

theorem nonbip_rank [NeZero (2 : K)] (Q : V →ₗ[K] V →ₗ[K] K)
    (sym : ∀ x y, Q x y = Q y x) (P : ι → V) (iso : ∀ i, Q (P i) (P i) = 0)
    (nonbip : ¬ ∃ color : ι → Bool, ∀ i j, Q (P i) (P j) ≠ 0 → color i ≠ color j) :
    3 ≤ finrank K (LinearMap.range Q) := by
  by_contra! h
  exact nonbip (isotropic_bipartite Q sym P iso (by omega))

/-- Specialization to the symmetrized interpolant in Proposition 6.1. -/
theorem interpolant_rank [NeZero (2 : K)] (M : V →ₗ[K] V →ₗ[K] K)
    (P : ι → V) (diag : ∀ i, M (P i) (P i) = 0)
    (nonbip : ¬ ∃ color : ι → Bool, ∀ i j,
      M (P i) (P j) + M (P j) (P i) ≠ 0 → color i ≠ color j) :
    3 ≤ finrank K (LinearMap.range (M + M.flip)) := by
  exact nonbip_rank (M + M.flip) (fun x y => add_comm _ _) P
    (fun i => by simp [diag]) nonbip

end Graver.Divisor

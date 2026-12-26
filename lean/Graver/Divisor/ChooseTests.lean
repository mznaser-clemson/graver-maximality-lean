import Graver.Deletion.Common
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Selecting two tests and retaining independence under variation -/
namespace Graver.Divisor
open Matrix Module Graver.Deletion.Common

/-- If all the tests together cut down to at most a line, two of their
rows are independent. No finiteness assumption on the test set is needed. -/
theorem choose_tests {ι : Type*} (T : ι → Three) (K : Submodule ℝ Three)
    (dim : finrank ℝ K ≤ 1)
    (detect : ∀ s, (∀ i, T i ⬝ᵥ s = 0) → s ∈ K) :
    ∃ i j, LinearIndependent ℝ ![T i,T j] := by
  have hf : finrank ℝ Three = 3 := by simp [Three]
  obtain ⟨i,hi⟩ : ∃ i, T i ≠ 0 := by
    by_contra! h
    have ht : K = ⊤ := top_unique (fun s _ => detect s (by intro j; rw [h,zero_dotProduct]))
    rw [ht,finrank_top,hf] at dim
    contradiction
  by_contra! hn
  let F : Three →ₗ[ℝ] ℝ :=
    { toFun := fun s => T i ⬝ᵥ s
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hk : LinearMap.ker F ≤ K := by
    intro s hs
    apply detect
    intro j
    have h := hn i j
    rw [LinearIndependent.pair_iff' hi,not_forall_not] at h
    obtain ⟨c,hc⟩ := h
    change T i ⬝ᵥ s = 0 at hs
    rw [← hc,smul_dotProduct,hs,smul_zero]
  have h₁ := Submodule.finrank_mono hk
  have h₂ := (LinearMap.range F).finrank_le
  rw [Module.finrank_self] at h₂
  have h₃ := F.finrank_range_add_finrank_ker
  omega

/-- Applies in particular to the four homogeneous position parameters. -/
theorem open_independent {X : Type*} [TopologicalSpace X]
    {A B : X → Three} (ha : Continuous A) (hb : Continuous B) :
    IsOpen {z | LinearIndependent ℝ ![A z,B z]} := by
  have hc : Continuous (fun z => A z ×₃ B z) := by
    have u := continuous_pi_iff.mp ha
    have v := continuous_pi_iff.mp hb
    apply continuous_pi_iff.mpr
    intro i
    fin_cases i
    · exact ((u 1).mul (v 2)).sub ((u 2).mul (v 1))
    · exact ((u 2).mul (v 0)).sub ((u 0).mul (v 2))
    · exact ((u 0).mul (v 1)).sub ((u 1).mul (v 0))
  simp only [← crossProduct_ne_zero_iff_linearIndependent]
  exact isOpen_ne_fun hc continuous_const

end Graver.Divisor

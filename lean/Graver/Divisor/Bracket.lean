import Graver.Divisor.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # A direct bracket argument on the pinned fiber

For the two fields X and Y associated with labels i and j, the
individual positions satisfy Xpᵢ = Ypⱼ = 0 and Ypᵢ = -Xpⱼ. The
remaining augmented coordinate says (pⱼ-pᵢ) ⋅ Ypᵢ = 0. Differentiating
along X gives a nonzero mixed rate at [X,Y] whenever Ypᵢ ≠ 0.
-/
noncomputable section
namespace Graver.Divisor
open Matrix Topology Filter Graver.Deletion.Common

def velocity (f X : Three → Three) (x : Three) := fderiv ℝ f x (X x)
def bracket (X Y : Three → Three) (x : Three) :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

variable {f g X Y : Three → Three} {x : Three}

private theorem second (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl

/-- A component of the Lie bracket when X kills f locally. -/
theorem bracket_component (hf : ContDiffAt ℝ 2 f x)
    (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x)
    (hz : velocity f X =ᶠ[𝓝 x] fun _ => 0) :
    fderiv ℝ f x (bracket X Y x) = fderiv ℝ (velocity f Y) x (X x) := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have he := ((second hf).hasFDerivAt.clm_apply hx.hasFDerivAt).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : Three) x).congr_of_eventuallyEq hz)
  have hu := congrArg (fun l : Three →L[ℝ] Three => l (Y x)) he
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply] at hu
  unfold bracket velocity
  rw [((second hf).hasFDerivAt.clm_apply hy.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,map_sub]
  rw [hs (X x) (Y x), eq_neg_of_add_eq_zero_right hu, sub_eq_add_neg]

private def inner3 : Three →L[ℝ] Three →L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : Three →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : Three →L[ℝ] ℝ)

private theorem inner3_apply (u v : Three) : inner3 u v = u ⬝ᵥ v := by
  simp [inner3,ContinuousLinearMap.sum_apply,dotProduct]

private theorem diff_dot_zero (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x)
    (he : ∀ᶠ y in 𝓝 x, f y ⬝ᵥ g y = 0) (u : Three) :
    f x ⬝ᵥ (fderiv ℝ g x u) + (fderiv ℝ f x u) ⬝ᵥ g x = 0 := by
  have hh : (fun y => inner3 (f y) (g y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [he] with y hy using (inner3_apply _ _).trans hy
  have eq := ((inner3.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hg.hasFDerivAt).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hh)
  have h := congrArg (fun l : Three →L[ℝ] ℝ => l u) eq
  simpa [ContinuousLinearMap.flip_apply,inner3_apply] using h

/-- A nonzero cross velocity forces a nonzero mixed rate under the bracket. -/
theorem bracket_rate (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x)
    (hz : velocity f X =ᶠ[𝓝 x] fun _ => 0)
    (hp : ∀ᶠ y in 𝓝 x, (g y - f y) ⬝ᵥ velocity f Y y = 0)
    (hn : velocity g X x = -velocity f Y x) :
    (g x - f x) ⬝ᵥ (fderiv ℝ f x (bracket X Y x)) =
      velocity f Y x ⬝ᵥ velocity f Y x := by
  have hu := (hg.differentiableAt (by norm_num)).sub (hf.differentiableAt (by norm_num))
  have hv : DifferentiableAt ℝ (velocity f Y) x := (second hf).clm_apply hy
  have h := diff_dot_zero hu hv hp (X x)
  rw [← bracket_component hf hx hy hz,
    ((hg.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv,
    ContinuousLinearMap.sub_apply] at h
  change (g x - f x) ⬝ᵥ (fderiv ℝ f x (bracket X Y x)) +
    (velocity g X x - velocity f X x) ⬝ᵥ velocity f Y x = 0 at h
  rw [hz.self_of_nhds,sub_zero,hn,neg_dotProduct,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

/-- Homogeneous velocities, including the last coordinate. -/
def augmented (p u : Three) : Three × ℝ := (u,-(p ⬝ᵥ u))

private theorem augmented_anti {p q u v : Three}
    (he : augmented p u = -augmented q v) :
    u = -v ∧ (q-p) ⬝ᵥ u = 0 := by
  have h : u = -v := congrArg Prod.fst he
  have h' : -(p ⬝ᵥ u) = -(-(q ⬝ᵥ v)) := congrArg Prod.snd he
  rw [h,dotProduct_neg,neg_neg,neg_neg] at h'
  exact ⟨h,by rw [h,sub_dotProduct,dotProduct_neg,dotProduct_neg,h',sub_self]⟩

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {P : ι → V} {D : V →ₗ[ℝ] Three} {B : Three →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {M : Three →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {t : Three}

omit [FiniteDimensional ℝ V] in
/-- On a smooth chart, the alternating augmented velocities force
the bracket condition. Only the physical coordinates are differentiated.
The frame of tangent coordinates at x may be any linear isomorphism. -/
theorem chart_brackets (H : Setup P D B M t)
    (p X : ι → Three → Three) (E : Three ≃ₗ[ℝ] Three)
    (hs : ∀ i, ContDiffAt ℝ 2 (p i) x)
    (hd : ∀ i, DifferentiableAt ℝ (X i) x)
    (a : ℝ) (ha₀ : a ≠ 0) (hx : ∀ i, X i x = a • E (D (P i)))
    (hv : ∀ i j s, M s (P i) (P j) =
      (p j x - p i x) ⬝ᵥ (fderiv ℝ (p i) x (E s)))
    (ha : ∀ i j, ∀ᶠ y in 𝓝 x, augmented (p i y) (velocity (p i) (X j) y) =
      -augmented (p j y) (velocity (p j) (X i) y)) :
    Setup.Brackets P D M := by
  have hz (i) : velocity (p i) (X i) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ha i i] with y hy
    have h := (augmented_anti hy).1
    have e : (2 : ℝ) • velocity (p i) (X i) y = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  have rate (i j) := bracket_rate (hs i) (hs j) (hd i) (hd j) (hz i)
    (by filter_upwards [ha i j] with y hy using (augmented_anti hy).2)
    (augmented_anti (ha j i).self_of_nhds).1
  intro i j hn
  have hne : velocity (p j) (X i) x ≠ 0 := by
    intro he
    unfold velocity at he
    rw [hx,map_smul] at he
    have he' := (smul_eq_zero.mp he).resolve_left ha₀
    apply hn
    have hinc : Submodule.span ℝ (Set.range P) ≤ LinearMap.ker (M (D (P i)) (P j)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change M (D (P i)) (P j) (P k) = 0
      rw [hv,he',dotProduct_zero]
    rwa [H.anchors,top_le_iff,LinearMap.ker_eq_top] at hinc
  refine ⟨E.symm (bracket (X i) (X j) x),?_⟩
  have flip : bracket (X j) (X i) x = -bracket (X i) (X j) x := by
    simp [bracket]
  have e := rate j i
  rw [flip,map_neg,dotProduct_neg] at e
  have hi := rate i j
  rw [(augmented_anti (ha i j).self_of_nhds).1,neg_dotProduct,dotProduct_neg,neg_neg] at hi
  rw [hv,hv,E.apply_symm_apply,hi]
  refine ⟨mt dotProduct_self_eq_zero.mp hne,?_⟩
  rw [← e, neg_add_cancel]

/-- This excludes the whole common-divisor geometry from the explicit
chart and first-order hypotheses above. -/
theorem impossible_chart (H : Setup P D B M t)
    (p X : ι → Three → Three) (E : Three ≃ₗ[ℝ] Three)
    (hs : ∀ i, ContDiffAt ℝ 2 (p i) x)
    (hd : ∀ i, DifferentiableAt ℝ (X i) x)
    (a : ℝ) (ha₀ : a ≠ 0) (hx : ∀ i, X i x = a • E (D (P i)))
    (hv : ∀ i j s, M s (P i) (P j) =
      (p j x - p i x) ⬝ᵥ (fderiv ℝ (p i) x (E s)))
    (ha : ∀ i j, ∀ᶠ y in 𝓝 x, augmented (p i y) (velocity (p i) (X j) y) =
      -augmented (p j y) (velocity (p j) (X i) y)) : False :=
  H.impossible_of_brackets (chart_brackets H p X E hs hd a ha₀ hx hv ha)

end Graver.Divisor

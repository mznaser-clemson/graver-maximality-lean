import Graver.Divisor.Classification
import Graver.Divisor.Bracket
import Graver.Divisor.Recover
import Mathlib.Tactic.Linarith

/-! # The common divisor branch on a smooth three-dimensional chart

This is a local theorem about a family of test rows and interpolants.
It does not construct the chart from a graph. A moving tangent frame
is allowed. The polynomial factors are chosen pointwise only and need
no assumed regularity. -/

noncomputable section
namespace Graver.Divisor
open Matrix Topology Filter Graver.Deletion Graver.Deletion.Common Graver.Deletion.Signed

abbrev Four := Fin 4 → ℝ
abbrev Form := Three →ₗ[ℝ] Four →ₗ[ℝ] Four →ₗ[ℝ] ℝ
abbrev Test := Row (Fin 4)
def point (p : Three) : Four := ![p 0,p 1,p 2,1]
def minors (a b : Test) (z : Four) := evaluate a z ×₃ evaluate b z

/-- Pointwise inputs to the common-divisor case. The final field is the
usual augmented velocity of an affine position. -/
structure LocalData {ι : Type*} (a b : Test) (M : Form)
    (p : ι → Three → Three) (E : Three ≃ₗ[ℝ] Three) (y : Three) : Prop where
  linearA : ∀ i, (a i).IsHomogeneous 1
  linearB : ∀ i, (b i).IsHomogeneous 1
  common : ∃ q, ¬ IsUnit q ∧ ∀ i j, q ∣ Minors.minor a b i j
  anchors : Submodule.span ℝ (Set.range (fun i => point (p i y))) = ⊤
  good : ∃ (G : Four → Prop) (g : Four → Three), GoodParameters ℝ G ∧
    (∀ z, G z → LinearIndependent ℝ ![evaluate a z,evaluate b z]) ∧
    (∀ z, G z → evaluate a z ⬝ᵥ g z = 0 ∧ evaluate b z ⬝ᵥ g z = 0) ∧
    (∀ z, G z → M (g z) z = 0) ∧
    (∀ z, G z → 3 ≤ Module.finrank ℝ (LinearMap.range (M (g z) + (M (g z)).flip)))
  represents : ∀ i s q, M s (point (p i y)) (point q) =
    (q - p i y) ⬝ᵥ (fderiv ℝ (p i) y (E s))

variable {ι : Type*} {p : ι → Three → Three} {x : Three}

theorem LocalData.factor {a b : Test} {M : Form} {E : Three ≃ₗ[ℝ] Three}
    (H : LocalData a b M p E x) :
    ∃ (D : Four →ₗ[ℝ] Three) (B : Three →ₗ[ℝ] Four →ₗ[ℝ] ℝ)
      (t : Three) (L : Four →ₗ[ℝ] ℝ),
      Setup (fun i => point (p i x)) D B M t ∧
      (∀ z, minors a b z = L z • D z) ∧ (∃ z, minors a b z ≠ 0) := by
  obtain ⟨G,g,hg,hind,hker,hkill,hsym⟩ := H.good
  obtain ⟨D,hd,L,he,_,B,hB⟩ :=
    restored a b H.linearA H.linearB H.common G g hg hind hker M hkill hsym
  obtain ⟨z,hz⟩ := hg.inhabited
  refine ⟨D,B,g z,L,⟨by simp [Four],H.anchors,hd,hB,?_,hsym z hz⟩,
    he,z,crossProduct_ne_zero_iff_linearIndependent.mpr (hind z hz)⟩
  intro i s
  rw [H.represents,sub_self,zero_dotProduct]

private theorem opposite {p q u v : Three}
    (h : ∀ z : Three, (z - p) ⬝ᵥ u = -((z - q) ⬝ᵥ v)) :
    augmented p u = -augmented q v := by
  have h₀ := h 0
  simp only [zero_sub,neg_dotProduct,neg_neg] at h₀
  have h₁ : u = -v := by
    apply eq_neg_of_add_eq_zero_left
    apply dotProduct_self_eq_zero.mp
    have he := h (u + v)
    rw [sub_dotProduct,sub_dotProduct] at he
    rw [dotProduct_add]
    linarith
  exact Prod.ext h₁ (by simpa [augmented] using h₀)

/-- An arbitrary pair of fixed auxiliary points gives alternating
fields, including at parameters where the recovery scalar is zero. -/
theorem LocalData.alternating {a b : Test} {M : Form} {E : Three ≃ₗ[ℝ] Three}
    (H : LocalData a b M p E x) (e f : Four) (r : Three) (i j : ι) :
    augmented (p i x) (fderiv ℝ (p i) x
      (E (recover (minors a b) e f r (point (p j x))))) =
    -augmented (p j x) (fderiv ℝ (p j) x
      (E (recover (minors a b) e f r (point (p i x))))) := by
  obtain ⟨D,B,t,L,h,he,_⟩ := H.factor
  apply opposite
  intro z
  rw [← H.represents,← H.represents,recover_eq he,recover_eq he]
  simp only [map_smul,LinearMap.smul_apply,h.factor]
  rw [← cross_anticomm (D (point (p j x))),map_neg]
  simp

private theorem diff_point {u : Three → Three} (h : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y => point (u y)) x := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact differentiableAt_pi.mp h 0
  · exact differentiableAt_pi.mp h 1
  · exact differentiableAt_pi.mp h 2
  · exact differentiableAt_const _

/-- The whole common divisor branch on a chart. It suffices that the
tests and frame take differentiable sections to differentiable sections. -/
theorem impossible_local (a b : Three → Test) (M : Three → Form)
    (E : Three → Three ≃ₗ[ℝ] Three)
    (hs : ∀ i, ContDiffAt ℝ 2 (p i) x)
    (ha : ∀ z : Three → Four, DifferentiableAt ℝ z x →
      DifferentiableAt ℝ (fun y => evaluate (a y) (z y)) x)
    (hb : ∀ z : Three → Four, DifferentiableAt ℝ z x →
      DifferentiableAt ℝ (fun y => evaluate (b y) (z y)) x)
    (he : ∀ z : Three → Three, DifferentiableAt ℝ z x →
      DifferentiableAt ℝ (fun y => E y (z y)) x)
    (hl : ∀ᶠ y in 𝓝 x, LocalData (a y) (b y) (M y) p (E y) y) : False := by
  have H := hl.self_of_nhds
  obtain ⟨D,B,t,L,h,hK,hne⟩ := H.factor
  obtain ⟨e,f,r,hw⟩ := recovery_point hK hne h.onto
  let F := fun y => minors (a y) (b y)
  let X := fun i y => E y (recover (F y) e f r (point (p i y)))
  have hF : ∀ z : Three → Four, DifferentiableAt ℝ z x →
      DifferentiableAt ℝ (fun y => F y (z y)) x :=
    fun z hz => differentiable_cross (ha z hz) (hb z hz)
  have hd (i) : DifferentiableAt ℝ (X i) x :=
    he _ (differentiable_recover F hF e f r
      (diff_point ((hs i).differentiableAt (by norm_num))))
  apply impossible_chart h p X (E x) hs hd _ hw
  · intro i
    dsimp only [X,F]
    rw [recover_eq hK,map_smul]
  · exact fun i j s => H.represents i s (p j x)
  · intro i j
    filter_upwards [hl] with y hy using hy.alternating e f r i j

end Graver.Divisor

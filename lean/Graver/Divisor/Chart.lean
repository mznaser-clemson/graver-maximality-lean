import Graver.Divisor.Generic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A regular three-parameter chart with rational velocity entries

Take a square list of placement constraints and coordinate functions.
The three chosen free slots give local coordinates. Cramer's identity
makes the derivatives rational in the ambient placement even though
the inverse function itself may fail to be rational.
-/

noncomputable section
namespace Graver.Divisor
open Matrix MvPolynomial Filter Topology Graver.Deletion.Common
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

abbrev Space (σ : Type*) := σ → ℝ
abbrev Jacobian (σ : Type*) := Matrix σ σ (MvPolynomial σ ℚ)

def atPoint (A : Jacobian σ) (p : Space σ) : Matrix σ σ ℝ :=
  (aeval p).mapMatrix A

def differential (A : Jacobian σ) (p : Space σ) : Space σ →L[ℝ] Space σ :=
  (atPoint A p).mulVecLin.toContinuousLinearMap

/-- The local inverse restricted to the affine three-plane of outputs. -/
theorem chart_inverse (f : Space σ → Space σ) (z : Space σ)
    (A : Jacobian σ) (L : Three →L[ℝ] Space σ)
    (hs : ContDiffAt ℝ 2 f z)
    (hd : HasFDerivAt f (differential A z) z)
    (hn : (atPoint A z).det ≠ 0) :
    ∃ F : Three → Space σ, F 0 = z ∧ ContDiffAt ℝ 2 F 0 ∧
      ∀ᶠ y in 𝓝 (0 : Three), f (F y) = f z + L y := by
  have hi : Function.Injective (atPoint A z).mulVecLin :=
    mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  let E := (LinearEquiv.ofBijective (atPoint A z).mulVecLin
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have he : HasFDerivAt f (E : Space σ →L[ℝ] Space σ) z := hd
  have h₁ : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  let g := hs.localInverse he h₁
  let a := fun y => f z + L y
  have ha : ContDiffAt ℝ 2 a 0 := contDiffAt_const.add L.contDiff.contDiffAt
  have h₀ : a 0 = f z := by simp [a]
  refine ⟨g ∘ a,?_,?_,?_⟩
  · rw [Function.comp_apply,h₀]
    exact hs.localInverse_apply_image he h₁
  · apply ContDiffAt.comp _ _ ha
    rw [h₀]
    exact hs.to_localInverse he h₁
  · have ht : Tendsto a (𝓝 0) (𝓝 (f z)) := by
      simpa only [h₀] using ha.continuousAt.tendsto
    exact ht.eventually (hs.hasStrictFDerivAt' he h₁).eventually_right_inverse

/-- The linearized chart equation holds on a neighborhood. -/
theorem chart_equation {f : Space σ → Space σ} {z : Space σ}
    {A : Jacobian σ} {L : Three →L[ℝ] Space σ}
    {F : Three → Space σ} (hf : F 0 = z)
    (hs : ContDiffAt ℝ 2 F 0)
    (hd : ∀ᶠ w in 𝓝 z, HasFDerivAt f (differential A w) w)
    (he : ∀ᶠ y in 𝓝 (0 : Three), f (F y) = f z + L y) :
    ∀ᶠ y in 𝓝 (0 : Three), ∀ s, atPoint A (F y) *ᵥ fderiv ℝ F y s = L s := by
  have ht : Tendsto F (𝓝 0) (𝓝 z) := hf ▸ hs.continuousAt.tendsto
  filter_upwards [ht.eventually hd,hs.eventually (by simp),eventually_eventually_nhds.mpr he]
    with y hY hy ho
  have h₁ := (hY.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).unique
    ((L.hasFDerivAt.const_add (f z)).congr_of_eventuallyEq ho)
  intro s
  exact DFunLike.congr_fun h₁ s

/-- Insert the three free coordinates into the output vector. -/
def freeSlots (u : Fin 3 → σ) : Three →L[ℝ] Space σ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : Three →L[ℝ] ℝ).smulRight
    (Pi.single (u i) 1 : Space σ)

omit [Fintype σ] in
theorem freeSlots_unit (u : Fin 3 → σ) (i : Fin 3) :
    freeSlots u (Pi.single i 1) = Pi.single (u i) 1 := by
  simp [freeSlots,ContinuousLinearMap.sum_apply,Pi.single_apply]

theorem chart_regular {A : Jacobian σ} {F : Three → Space σ}
    (u : Fin 3 → σ) (hs : ContDiffAt ℝ 2 F 0)
    (hn : (atPoint A (F 0)).det ≠ 0)
    (he : ∀ᶠ y in 𝓝 (0 : Three), ∀ s,
      atPoint A (F y) *ᵥ fderiv ℝ F y s = freeSlots u s) :
    RegularMap F 0 (fun y => (fderiv ℝ F y).toLinearMap) := by
  have hd : ∀ i, DifferentiableAt ℝ (fun y => F y i) 0 :=
    differentiableAt_pi.mp (hs.differentiableAt (by norm_num))
  have hdet : Regular F 0 (fun y => aeval (F y) A.det) :=
    ⟨A.det,1,Eventually.of_forall (by intro y; simp)⟩
  have nz : aeval (F 0) A.det ≠ 0 := by rw [AlgHom.map_det]; exact hn
  have hu := (hdet.differentiable hd).continuousAt.eventually_ne nz
  intro j i
  refine ⟨A.adjugate i (u j),A.det,?_⟩
  filter_upwards [hu,he] with y hy h
  refine ⟨hy,?_⟩
  have hm := congrArg (fun q => (atPoint A (F y)).adjugate *ᵥ q) (h (Pi.single j 1))
  change (atPoint A (F y)).adjugate *ᵥ (atPoint A (F y) *ᵥ _) =
    (atPoint A (F y)).adjugate *ᵥ _ at hm
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,freeSlots_unit,
      mulVec_single_one] at hm
  rw [mul_comm,AlgHom.map_det]
  have h₁ := congrFun hm i
  rw [atPoint,← AlgHom.map_adjugate] at h₁
  exact h₁

/-- A nonsingular polynomial Jacobian gives all chart derivatives as
regular rational functions of the ambient point. -/
theorem regular_chart (f : Space σ → Space σ) (z : Space σ)
    (A : Jacobian σ) (u : Fin 3 → σ)
    (hs : ContDiffAt ℝ 2 f z)
    (hd : ∀ᶠ w in 𝓝 z, HasFDerivAt f (differential A w) w)
    (hn : (atPoint A z).det ≠ 0) :
    ∃ F : Three → Space σ, F 0 = z ∧ ContDiffAt ℝ 2 F 0 ∧
      (∀ᶠ y in 𝓝 (0 : Three), f (F y) = f z + freeSlots u y) ∧
      (∀ᶠ y in 𝓝 (0 : Three), ∀ s, atPoint A (F y) *ᵥ fderiv ℝ F y s = freeSlots u s) ∧
      RegularMap F 0 (fun y => (fderiv ℝ F y).toLinearMap) := by
  obtain ⟨F,hz,hF,hf⟩ := chart_inverse f z A (freeSlots u) hs hd.self_of_nhds hn
  have he := chart_equation hz hF hd hf
  exact ⟨F,hz,hF,hf,he,chart_regular u hF (by rw [hz]; exact hn) he⟩

/-- A label corresponds to three specified ambient slots. -/
def selectSlots (i : Fin 3 → σ) : Space σ →L[ℝ] Three :=
  ContinuousLinearMap.pi (fun k => ContinuousLinearMap.proj (i k))

def label (F : Three → Space σ) (i : Fin 3 → σ) (y : Three) : Three :=
  selectSlots i (F y)

omit [Fintype σ] [DecidableEq σ] in
theorem label_reg {F : Three → Space σ} (i : Fin 3 → σ) :
    RegularVec F 0 (label F i) := fun k => Regular.coordinate (i k)

omit [DecidableEq σ] in
theorem label_deriv {F : Three → Space σ} (i : Fin 3 → σ)
    {y : Three} (hd : DifferentiableAt ℝ F y) :
    fderiv ℝ (label F i) y = (selectSlots i).comp (fderiv ℝ F y) :=
  ((selectSlots i).hasFDerivAt.comp y hd.hasFDerivAt).fderiv

omit [DecidableEq σ] in
theorem label_velocity {F : Three → Space σ} (i : Fin 3 → σ)
    (hs : ContDiffAt ℝ 2 F 0)
    (hV : RegularMap F 0 (fun y => (fderiv ℝ F y).toLinearMap)) :
    RegularMap F 0 (fun y => (fderiv ℝ (label F i) y).toLinearMap) := by
  intro j k
  obtain ⟨p,q,h⟩ := hV j (i k)
  refine ⟨p,q,?_⟩
  filter_upwards [h,hs.eventually (by simp)] with y hy h'
  rw [label_deriv i (h'.differentiableAt (by norm_num))]
  exact hy

/-- Test on homogeneous position z against the velocity of label i.
This is linear in z. Its j-th coordinate uses the j-th tangent direction. -/
def testRows (w : Space σ) (V : Three → Space σ) (i : Fin 3 → σ) :
    Four →ₗ[ℝ] Three where
  toFun z j := (fun k : Fin 3 => z k.castSucc - z 3 * w (i k)) ⬝ᵥ
    (fun k => V (Pi.single j 1) (i k))
  map_add' z u := by
    funext j
    simp [vec3_dotProduct]
    ring
  map_smul' a z := by
    funext j
    simp [vec3_dotProduct]
    ring

omit [Fintype σ] [DecidableEq σ] in
theorem testRows_regular {F : Three → Space σ} (i : Fin 3 → σ)
    (hV : RegularMap F 0 (fun y => (fderiv ℝ F y).toLinearMap)) :
    RegularMap F 0 (fun y => testRows (F y) (fderiv ℝ F y) i) := by
  intro j k
  have hj := RegularVec.basis (F := F) (x := (0:Three)) j
  apply RegularVec.dot (u := fun y l => (Pi.single j (1:ℝ) : Four) l.castSucc -
    (Pi.single j (1:ℝ) : Four) 3 * F y (i l))
    (v := fun y l => fderiv ℝ F y (Pi.single k 1) (i l))
  · exact fun l => (hj l.castSucc).sub ((hj 3).mul (Regular.coordinate (i l)))
  · exact fun l => hV k (i l)

/-- Inputs stated at one placement. I gives the anchors, i and j
the two test labels. V gives tangent vectors in free-slot coordinates. -/
structure AtBase {ι : Type*} (z : Space σ) (V : Three → Space σ)
    (I : ι → Fin 3 → σ) (i j : Fin 3 → σ)
    (a b : Test) (M : Form) : Prop where
  linearA : ∀ k, (a k).IsHomogeneous 1
  linearB : ∀ k, (b k).IsHomogeneous 1
  testA : ∀ q, testRows z V i q = Graver.Deletion.Signed.evaluate a q
  testB : ∀ q, testRows z V j q = Graver.Deletion.Signed.evaluate b q
  common : ∃ d, ¬ IsUnit d ∧ ∀ h k, d ∣ Graver.Deletion.Minors.minor a b h k
  span : Submodule.span ℝ (Set.range (fun k => point (selectSlots (I k) z))) = ⊤
  good : ∃ (G : Four → Prop) (g : Four → Three), Graver.Deletion.GoodParameters ℝ G ∧
    (∀ q, G q → LinearIndependent ℝ ![testRows z V i q,testRows z V j q]) ∧
    (∀ q, G q → testRows z V i q ⬝ᵥ g q = 0 ∧ testRows z V j q ⬝ᵥ g q = 0) ∧
    (∀ q, G q → M (g q) q = 0) ∧
    (∀ q, G q → 3 ≤ Module.finrank ℝ (LinearMap.range (M (g q) + (M (g q)).flip)))
  represents : ∀ k s q, M s (point (selectSlots (I k) z)) (point q) =
    (q - selectSlots (I k) z) ⬝ᵥ selectSlots (I k) (V s)

/-- A base-point obstruction. The smooth family and the local choice of
tangent frame have been eliminated from the hypotheses. It remains to
supply a square nonsingular system of placement constraints and the rows
and ranks at that one placement. -/
theorem impossible_at_base {ι : Type*} {z : Space σ}
    (gen : AlgebraicIndependent ℚ z) (f : Space σ → Space σ)
    (A : Jacobian σ) (u : Fin 3 → σ)
    (hs : ContDiffAt ℝ 2 f z)
    (hd : ∀ᶠ w in 𝓝 z, HasFDerivAt f (differential A w) w)
    (hn : (atPoint A z).det ≠ 0)
    {V : Three → Space σ} (hV : ∀ s, atPoint A z *ᵥ V s = freeSlots u s)
    {I : ι → Fin 3 → σ} {i j : Fin 3 → σ} {a b : Test} {M : Form}
    (H : AtBase z V I i j a b M) : False := by
  obtain ⟨F,hz,hF,_,he,hr⟩ := regular_chart f z A u hs hd hn
  have hi : Function.Injective (atPoint A z).mulVec :=
    mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  have hv : ⇑(fderiv ℝ F 0) = V := by
    funext s
    apply hi
    rw [hV,← hz]
    exact he.self_of_nhds s
  let p := fun k => label F (I k)
  have pos (k) : p k 0 = selectSlots (I k) z := by simp only [p,label,hz]
  have sm (k) : ContDiffAt ℝ 2 (p k) 0 :=
    (selectSlots (I k)).contDiff.contDiffAt.comp 0 hF
  have localH : LocalData a b M p (LinearEquiv.refl ℝ Three) 0 := by
    refine ⟨H.linearA,H.linearB,H.common,?_,?_,?_⟩
    · simp only [pos]
      exact H.span
    · obtain ⟨G,g,hg,hi',hk,hm,hr'⟩ := H.good
      simp only [H.testA,H.testB] at hi' hk
      exact ⟨G,g,hg,hi',hk,hm,hr'⟩
    · intro k s q
      rw [pos,H.represents]
      rw [show p k = _ from rfl,label_deriv _ (hF.differentiableAt (by norm_num))]
      simp only [ContinuousLinearMap.comp_apply,LinearEquiv.refl_apply,hv]
  have gen' : AlgebraicIndependent ℚ (F 0) := by rw [hz]; exact gen
  exact impossible_generic gen'
    (differentiableAt_pi.mp (hF.differentiableAt (by norm_num)))
    (fun k => label_reg (I k)) sm (fun _ => LinearEquiv.refl ℝ Three)
    (fun _ h => h) (fun k => label_velocity (I k) hF hr) localH
    (testRows_regular i hr) (testRows_regular j hr)
    (fun q => by rw [hz,hv,H.testA]) (fun q => by rw [hz,hv,H.testB])

end Graver.Divisor

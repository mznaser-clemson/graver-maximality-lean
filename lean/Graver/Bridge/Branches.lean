import Graver.Bridge.ChangeBasis

/-! The two alternatives for the minors are exhaustive on a single
physical chart. The geometry in the coprime alternative is stated
in the anchor basis. The common factor alternative uses the original
affine basis. Neither alternative is an input to this theorem. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Coordinates Matrix

structure AnchorFrame (M : FieldMap) (A B : Test) where
  L : Vec ≃ₗ[ℝ] Vec
  c : Vec
  d : Vec
  data : FrameData (pull L M) (A.comp L.toLinearMap) (B.comp L.toLinearMap) c d
  transport : ∀ P Q (D : Coefficients (pull L M) (A.comp L.toLinearMap)
    (B.comp L.toLinearMap) c d P Q), Transported D

structure ChartAt {σ : Type*} (F : Three → σ → ℝ) (x : Three)
    (M : FieldMap) (A B : Test) where
  gen : AlgebraicIndependent ℚ (F x)
  dF : ∀ i, DifferentiableAt ℝ (fun y => F y i) x
  p : Fin 4 → Three → Three
  basis : Submodule.span ℝ (Set.range (fun i => Divisor.point (p i x))) = ⊤
  hp : ∀ i, Divisor.RegularVec F x (p i)
  hs : ∀ i, ContDiffAt ℝ 2 (p i) x
  E : Three → Three ≃ₗ[ℝ] Three
  he : ∀ z : Three → Three, DifferentiableAt ℝ z x →
      DifferentiableAt ℝ (fun y => E y (z y)) x
  hv : ∀ i, Divisor.RegularMap F x (fun y =>
      (fderiv ℝ (p i) y).toLinearMap.comp (E y).toLinearMap)
  represents : ∀ i s q, M s (Divisor.point (p i x)) (Divisor.point q) =
    (q - p i x) ⬝ᵥ (fderiv ℝ (p i) x (E x s))
  sections : ∀ T ∈ ({A,B} : Set Test), ∃ U : Three → Vec →ₗ[ℝ] Three,
    Divisor.RegularMap F x U ∧ ∀ z s, T z s = U x z ⬝ᵥ s

variable {M : FieldMap} {A B : Test} {G : Vec → Prop} {g : Vec → Motion}
  {σ : Type*} {F : Three → σ → ℝ} {x : Three}

theorem ChartAt.no_common (h : ChartAt F x M A B) (R : Restored M A B G g)
    (common : ∃ p, ¬ IsUnit p ∧ ∀ i j,
      p ∣ Minors.minor (polynomials A) (polynomials B) i j) : False := by
  have data : Divisor.LocalData (polynomials A) (polynomials B) M h.p (h.E x) x := by
    refine ⟨homogeneous A,homogeneous B,common,h.basis,
      ⟨G,g,open_parameters G R.ne R.openG,R.ind,?_,R.kill,R.sym⟩,h.represents⟩
    intro z hz
    rw [← evaluate_polynomials,← evaluate_polynomials]
    exact ⟨R.ha z hz,R.hb z hz⟩
  have sec (T : Test) (ht : T ∈ ({A,B} : Set Test)) :
      ∃ U : Three → Vec →ₗ[ℝ] Three, Divisor.RegularMap F x U ∧
        ∀ z, U x z = Signed.evaluate (polynomials T) z := by
    obtain ⟨U,hr,e⟩ := h.sections T ht
    refine ⟨U,hr,fun z => ?_⟩
    funext j
    have eq := e z (Pi.single j 1)
    rw [evaluate_polynomials] at eq
    simpa using eq.symm
  obtain ⟨U,hu,u⟩ := sec A (by simp)
  obtain ⟨V,hv,v⟩ := sec B (by simp)
  exact Divisor.impossible_generic h.gen h.dF h.hp h.hs h.E h.he h.hv data hu hv u v

theorem impossible_restoration (h : ChartAt F x M A B) (fr : AnchorFrame M A B)
    (R : Restored M A B G g) : False :=
  h.no_common R (Coordinates.common fr.L
    ((restore fr.L R).common_divisor fr.data fr.transport))

end Graver.Deletion

import Graver.Coprime.Plane

/-! A change of homogeneous coordinates preserves the common divisor
test. This permits the two branches to use different frames. -/
noncomputable section
namespace Graver.Deletion.Coordinates
open Common Cross Coprime MvPolynomial Matrix

abbrev Poly := MvPolynomial (Fin 4) ℝ

def substFrame (L : Vec ≃ₗ[ℝ] Vec) : Poly →+* Poly :=
  eval₂Hom C (fun i => ∑ j, C (L (basisFrame j) i) * X j)

theorem value (L : Vec ≃ₗ[ℝ] Vec) (z : Vec) (p : Poly) :
    eval z (substFrame L p) = eval (L z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [substFrame]
  | add x y hx hy => simp [hx,hy]
  | mul_X x i hx =>
    rw [map_mul,map_mul,hx,map_mul]
    congr 1
    have e := congrFun (expand L.toLinearMap z) i
    simp [substFrame,Finset.sum_apply]
    simpa [Finset.sum_apply,mul_comm] using e.symm

theorem reverse (L : Vec ≃ₗ[ℝ] Vec) (p : Poly) :
    substFrame L.symm (substFrame L p) = p := by
  apply MvPolynomial.funext
  intro z
  rw [value,value,L.apply_symm_apply]

theorem row_apply (T : Test) (z : Vec) (j : Fin 3) :
    eval z (polynomials T j) = T z (Pi.single j 1) := by
  rw [evaluate_polynomials]
  simp [Signed.evaluate]

theorem pull_row (L : Vec ≃ₗ[ℝ] Vec) (T : Test) (j : Fin 3) :
    substFrame L (polynomials T j) = polynomials (T.comp L.toLinearMap) j := by
  apply MvPolynomial.funext
  intro z
  rw [value,row_apply,row_apply]
  rfl

theorem common (L : Vec ≃ₗ[ℝ] Vec) {A B : Test}
    (h : ∃ p, ¬ IsUnit p ∧ ∀ i j, p ∣ Minors.minor (polynomials (A.comp L.toLinearMap))
        (polynomials (B.comp L.toLinearMap)) i j) :
    ∃ p, ¬ IsUnit p ∧ ∀ i j, p ∣ Minors.minor (polynomials A) (polynomials B) i j := by
  obtain ⟨p,np,div⟩ := h
  refine ⟨substFrame L.symm p,fun hu => np ?_,fun i j => ?_⟩
  · have := hu.map (substFrame L)
    exact (congrArg IsUnit (reverse L.symm p)).mp this
  · have d := div i j
    unfold Minors.minor at d
    rw [← pull_row,← pull_row,← pull_row,← pull_row,← map_mul,← map_mul,← map_sub] at d
    have f := map_dvd (substFrame L.symm) d
    rw [reverse] at f
    exact f

end Graver.Deletion.Coordinates

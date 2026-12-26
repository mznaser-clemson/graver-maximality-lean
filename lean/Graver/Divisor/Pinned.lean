import Graver.Divisor.Chart

/-! # Squared-distance and coordinate constraints on the pinned placement

A free slot is a coordinate row whose output may vary in the chart.
Other coordinate rows are pins. Rows of squared distances are twice
the usual linear rigidity rows, which leaves their kernels unchanged.
-/

noncomputable section
namespace Graver.Divisor
open Matrix MvPolynomial Filter Topology Graver.Deletion.Common

inductive Equation (σ : Type*) where
  | coordinate (i : σ)
  | distance (u v : Fin 3 → σ)

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

namespace Equation

def value (e : Equation σ) (p : Space σ) : ℝ :=
  match e with
  | coordinate i => p i
  | distance u v => ∑ k, (p (u k) - p (v k)) * (p (u k) - p (v k))

def proj (i : σ) : Space σ →L[ℝ] ℝ := ContinuousLinearMap.proj i

def linear (e : Equation σ) (p : Space σ) : Space σ →L[ℝ] ℝ :=
  match e with
  | coordinate i => proj i
  | distance u v => ∑ k, (2 * (p (u k) - p (v k))) • (proj (u k) - proj (v k))

def row (e : Equation σ) (j : σ) : MvPolynomial σ ℚ :=
  match e with
  | coordinate i => if i = j then 1 else 0
  | distance u v => ∑ k, (2 * (X (u k) - X (v k))) *
      ((if u k = j then 1 else 0) - (if v k = j then 1 else 0))

omit [DecidableEq σ] in
theorem smooth (e : Equation σ) : ContDiff ℝ 2 e.value := by
  cases e with
  | coordinate i => exact (proj i).contDiff
  | distance u v =>
    unfold value
    apply ContDiff.sum
    intro k _
    have h := ((proj (u k)).contDiff (n:=2)).sub (proj (v k)).contDiff
    exact h.mul h

omit [DecidableEq σ] in
theorem derivative (e : Equation σ) (p : Space σ) : HasFDerivAt e.value (e.linear p) p := by
  cases e with
  | coordinate i => exact (proj i).hasFDerivAt
  | distance u v =>
    simp only [value,linear]
    apply HasFDerivAt.sum (A := fun k (q : Space σ) => (q (u k) - q (v k)) * (q (u k) - q (v k)))
    intro k _
    have h := ((proj (u k)).hasFDerivAt (x:=p)).sub (proj (v k)).hasFDerivAt
    rw [two_mul,add_smul]
    exact h.mul h

omit [Fintype σ] in
theorem row_eval (e : Equation σ) (p : Space σ) (j : σ) :
    aeval p (e.row j) = e.linear p (Pi.single j 1) := by
  cases e with
  | coordinate i => simp [row,linear,proj,Pi.single_apply]
  | distance u v =>
    simp [row,linear,proj,ContinuousLinearMap.sum_apply,Pi.single_apply,map_ofNat]

end Equation

def constraints (S : σ → Equation σ) (p : Space σ) : Space σ := fun i => (S i).value p
def jacobian (S : σ → Equation σ) : Jacobian σ := Matrix.of fun i j => (S i).row j

omit [DecidableEq σ] in
theorem smooth_constraints (S : σ → Equation σ) : ContDiff ℝ 2 (constraints S) :=
  contDiff_pi.mpr (fun i => (S i).smooth)

theorem derivative_constraints (S : σ → Equation σ) (p : Space σ) :
    HasFDerivAt (constraints S) (differential (jacobian S) p) p := by
  have he : differential (jacobian S) p = ContinuousLinearMap.pi (fun i => (S i).linear p) := by
    apply ContinuousLinearMap.ext
    intro v
    have h : ∑ j, v j • (Pi.single j 1 : Space σ) = v := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← h,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul]
    congr 1
    funext i
    change ((atPoint (jacobian S) p) *ᵥ Pi.single j 1) i = (S i).linear p (Pi.single j 1)
    rw [mulVec_single_one]
    exact (S i).row_eval p j
  rw [he]
  exact hasFDerivAt_pi.mpr (fun i => (S i).derivative p)

/-- At one generic placement a square choice of independent distance
and coordinate rows excludes the common factor as soon as the two
restored tests and the physical interpolant are identified. -/
theorem impossible_pinned {ι : Type*} {z : Space σ}
    (gen : AlgebraicIndependent ℚ z) (S : σ → Equation σ) (u : Fin 3 → σ)
    (hn : (atPoint (jacobian S) z).det ≠ 0)
    {V : Three → Space σ} (hV : ∀ s, atPoint (jacobian S) z *ᵥ V s = freeSlots u s)
    {I : ι → Fin 3 → σ} {i j : Fin 3 → σ} {a b : Test} {M : Form}
    (H : AtBase z V I i j a b M) : False :=
  impossible_at_base gen (constraints S) (jacobian S) u (smooth_constraints S).contDiffAt
    (Eventually.of_forall (derivative_constraints S)) hn hV H

end Graver.Divisor

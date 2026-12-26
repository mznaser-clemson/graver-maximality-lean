import Graver.Bridge.FlatLaw
import Graver.Coprime.Pinned

/-! The outstanding inputs are the imported cofactor flat theorem
and the physical realization of the moving projective frame. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Spokes Complete Finset Cone Realization Anchors

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
variable {n : ℕ} {X : Finset (Fin n)} {F B : Family (Edge n)}
  {v x : Fin n} {p : Slot n → ℝ}

def ProjectivePaths (p : Slot n → ℝ) (B : Family (Edge n)) (x : Fin n)
    (F : Family (Edge n)) (X : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ D : Anchors p v, (∀ i, D.ids i ∈ neighbors B x) →
    ∀ d : Selected p x v X F, ∀ i ∈ neighbors F v, ∀ j ∈ neighbors F v,
    IndependentAt (test d.frame i) (test d.frame j) (columnAt p v) →
    ∀ P Q (C : Coefficients (D.normalized (U:=univ.erase x) (X:=X) (F:=F) d.frame)
      (D.testRow d.frame i) (D.testRow d.frame j)
      (D.position i) (D.position j) P Q), Persistence.Transport (Slot n) C

theorem proposition_six_one_of_paths (law : CofactorFlatLaw n)
    (gen : AlgebraicIndependent ℚ p)
    (h : FirstFailure n) (basis : Witness B) (low : valence B x = 5)
    (a : ¬ HasPivot B x) (hv : v ∈ neighbors B x) (flat : FlatAt B x F X v)
    (paths : ProjectivePaths p B x F X v) :
    spatial n (without F v) + 6 ≤ spatial n F := by
  refine deletion_estimate gen h basis low a hv flat
    (lists gen h basis low flat (smaller h flat law)) ?_
  intro D nbr d i hi j hj ind
  exact Coprime.Pinned.moving_charts D d.frame gen i j (paths D nbr d i hi j hj ind)

end Graver.Deletion

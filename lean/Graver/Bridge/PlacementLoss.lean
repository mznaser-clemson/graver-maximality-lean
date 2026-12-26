import Graver.Bridge.Near
import Graver.Frame.Coordinates
import Graver.Coprime.Persistence

noncomputable section
namespace Graver.Deletion.Anchors
open Common Cross Coprime Coordinates Matrix Module Spokes Complete Finset Filter Topology
open Graver.Placement Realization
variable {n : ℕ} {U X : Finset (Fin n)} {F : Family (Edge n)}
  {v : Fin n} {p : Slot n → ℝ}

abbrev BasisAfter (p : Slot n → ℝ) (U X : Finset (Fin n)) (F : Family (Edge n)) (v : Fin n) :=
  BasisAt p (U.erase v) X (without F v)

variable (D : Anchors p v)
def normalized (e : BasisAfter p U X F v) :=
  pull D.L ((D.fieldAt U X F).comp e.toLinearMap)
def testRow (e : BasisAfter p U X F v) (i : Fin n) :=
  (test e i).comp D.L.toLinearMap
def position (i : Fin n) := D.L.symm (columnAt p i)

theorem at_label (e : BasisAfter p U X F v) (r : Fin 4) (s : Motion) :
    D.normalized e s (basisFrame r) = (D.testRow e (D.a r)).flip s := by
  apply LinearMap.ext
  intro z
  change D.fieldOp (e s).val (D.L (basisFrame r)) (D.L z) =
    test e (D.a r) (D.L z) s
  rw [D.cols,D.at_anchor,test_homogeneous]
  rfl

theorem distinct (e : BasisAfter p U X F v) (i j : Fin n)
    (ind : IndependentAt (test e i) (test e j) (columnAt p v)) : i ≠ j := by
  rintro rfl
  exact (linearIndependent_fin2.mp ind).2 1 (one_smul _ _)

/-- The physical transformations that still need to be constructed.
The coordinate and diagonal conditions follow from the placement. -/
structure MovingCharts (e : BasisAfter p U X F v) (i j : Fin n) : Prop where
  anchors : ∀ r t, Persistence.RationalVariation (Slot n)
    (fun s => D.normalized e s (basisFrame r))
    (fun s => D.normalized e s (basisFrame t)) (basisFrame t)
  outer : ∀ r, Persistence.RationalVariation (Slot n)
    (fun s => D.normalized e s (basisFrame r)) (D.testRow e i).flip (D.position i)
  paths : ∀ P Q (C : Coefficients (D.normalized e) (D.testRow e i) (D.testRow e j)
    (D.position i) (D.position j) P Q), Persistence.Transport (Slot n) C

theorem convert_variations (gen : AlgebraicIndependent ℚ p)
    (H : Realization p (U.erase v) X (without F v))
    (L : H.L = D.L) (M : H.M = D.fieldAt U X F)
    (e : BasisAfter p U X F v) (i j : Fin n)
    (ind : IndependentAt (test e i) (test e j) (columnAt p v))
    (charts : D.MovingCharts e i j) : H.Variations e i j := by
  have he : H.interp e = D.normalized e := by unfold interp normalized; rw [L,M]
  have hr (k) : H.testL e k = D.testRow e k := by unfold testL testRow; rw [L]
  have hc (k) : H.coeff k = D.position k := by unfold coeff position; rw [L]
  constructor
  · rw [he]
    exact fun r t => (charts.anchors r t).physical
  · rw [he,hr,hc]
    exact fun r => (charts.outer r).physical
  · simp only [he,hr,hc]
    intro hi hj
    exact D.coordinates gen (distinct e i j ind)
      (fun r eq => hi r (by rw [eq]; exact D.at_label e r))
      (fun r eq => hj r (by rw [eq]; exact D.at_label e r))
  · intro P Q C
    exfalso
    rw [he,hr,hr,hc,hc] at C
    exact (charts.paths P Q C).impossible

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem loss_at_placement (gen : AlgebraicIndependent ℚ p) (sub : incl F (onSet U))
    (hv : v ∈ U) (line : finrank (FieldAt n) (Motions F (onSet U)) = 1)
    (inside : X ⊆ U.erase v) (big : 3 ≤ X.card) (clique : incl (onSet (insert v X)) F)
    (rest : D.Restorable U X F)
    (charts : ∀ d : Divisor.Selection (equations (U.erase v) X (without F v)) p,
      let e := d.frame
      ∀ i ∈ neighbors F v, ∀ j ∈ neighbors F v,
      IndependentAt (test e i) (test e j) (columnAt p v) → D.MovingCharts e i j) :
    spatial n (without F v) + 6 ≤ spatial n F := by
  have inc : insert v X ⊆ U := insert_subset hv (fun _ h => (mem_erase.mp (inside h)).2)
  have size := card_le_card (subset_insert v X)
  have dim := (kernel_dim gen inc (le_trans big size) clique sub).trans line
  obtain ⟨H,_,L,M,base,spokes⟩ := D.restore_from_one gen dim rest
  apply graph_loss_of_restored gen sub hv line inside big clique H base spokes
  exact fun d i hi j hj ind => D.convert_variations gen H L M d.frame i j ind (charts d i hi j hj ind)

end Graver.Deletion.Anchors

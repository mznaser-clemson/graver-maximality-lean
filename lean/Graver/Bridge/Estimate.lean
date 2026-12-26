import Graver.Bridge.Restore
import Graver.Frame.Interpolate
import Graver.Coprime.Coordinates

/-! Proposition 6.1 with the outstanding graph constructions displayed.
No input prescribes a motion, its rank, its minors or a choice of tests. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset Filter Topology Submodule
open Graver.Placement Divisor Realization Anchors

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
variable {n : ℕ} {X : Finset (Fin n)} {F B : Family (Edge n)}
  {v x : Fin n} {p : Slot n → ℝ}

theorem choose_anchors (gen : AlgebraicIndependent ℚ p) (low : valence B x = 5)
    (hv : v ∈ neighbors B x) :
    ∃ D : Anchors p v, ∀ i, D.ids i ∈ neighbors B x := by
  let R := (neighbors B x).erase v
  let e : Fin 4 ≃ ↥R := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,card_erase_of_mem hv,card_neighbors,low])
  let a := fun k => (e k).val
  have inj : Function.Injective a := fun _ _ eq => e.injective (Subtype.ext eq)
  have off (k) : a k ≠ v := (mem_erase.mp (e k).property).1
  obtain ⟨D,hD⟩ := anchorsOf gen a inj off
  refine ⟨D,?_⟩
  rintro (_|i)
  · exact hv
  · change D.a i ∈ neighbors B x
    rw [hD]
    exact (mem_erase.mp (e i).property).2

abbrev Selected (p : Slot n → ℝ) (x v : Fin n) (X : Finset (Fin n)) (F : Family (Edge n)) :=
  Divisor.Selection (equations ((univ.erase x).erase v) X (without F v)) p

/-- Reduction of the deletion estimate, including both polynomial
branches, to the flat's body structure and the transformed fibers. -/
theorem deletion_estimate (gen : AlgebraicIndependent ℚ p)
    (h : FirstFailure n) (basis : Witness B) (low : valence B x = 5)
    (a : ¬ HasPivot B x) (hv : v ∈ neighbors B x) (flat : FlatAt B x F X v)
    (lists : ∀ D : Anchors p v, (∀ i, D.ids i ∈ neighbors B x) → D.Lists F)
    (charts : ∀ D : Anchors p v, (∀ i, D.ids i ∈ neighbors B x) →
      ∀ d : Selected p x v X F, ∀ i ∈ neighbors F v, ∀ j ∈ neighbors F v,
      IndependentAt (test d.frame i) (test d.frame j) (columnAt p v) →
      D.MovingCharts (U:=univ.erase x) (X:=X) (F:=F) d.frame i j) :
    spatial n (without F v) + 6 ≤ spatial n F := by
  obtain ⟨D,nbr⟩ := choose_anchors gen low hv
  have localFlat := D.restorable gen h basis low a flat nbr (lists D nbr)
    (affineNearby gen h basis low a)
  exact D.loss_at_placement gen flat.sub flat.old flat.line flat.inside flat.big
    flat.clique localFlat (charts D nbr)

end Graver.Deletion

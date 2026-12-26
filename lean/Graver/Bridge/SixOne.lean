import Graver.Bridge.Proposition
import Graver.Bridge.Existence
import Graver.Coprime.Transport

/-! The deletion estimate for an actual flat of a least witness.
The only imported mathematical statement still required here is
the cofactor flat law (ordering and rank formula). -/
noncomputable section
namespace Graver.Deletion
open Module Spokes Complete Finset Cone

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
variable {n : ℕ} {X : Finset (Fin n)} {F B : Family (Edge n)}
  {v x : Fin n}

theorem deletion_on_flat (law : CofactorFlatLaw n)
    (h : FirstFailure n) (basis : Witness B) (low : valence B x = 5)
    (a : ¬ HasPivot B x) (hv : v ∈ neighbors B x) (flat : FlatAt B x F X v) :
    spatial n (without F v) + 6 ≤ spatial n F := by
  obtain ⟨p,gen⟩ := Placement.exists_real n
  refine deletion_estimate gen h basis low a hv flat
    (lists gen h basis low flat (smaller h flat law)) ?_
  intro D _ d i _ j _ _
  exact Coprime.Pinned.graph_charts D d.frame gen i j

theorem proposition_six_one (law : CofactorFlatLaw n)
    (h : FirstFailure n) (basis : Witness B) (low : valence B x = 5)
    (a : ¬ HasPivot B x) (hv : v ∈ neighbors B x)
    (sub : incl F (oldPairs x)) (keep : incl (without B x) F)
    (flat : ∀ e, oldPairs x e → (spatial n).spans F e → F e)
    (line : finrank (FieldAt n) (Motions F (oldPairs x)) = 1)
    (old : X ⊆ univ.erase x) (vx : v ∈ X) (big : 4 ≤ X.card) (clique : incl (onSet X) F) :
    spatial n (without F v) + 6 ≤ spatial n F := by
  apply deletion_on_flat (X:=X.erase v) law h basis low a hv
  refine ⟨sub,keep,flat,line,old vx,erase_subset_erase v old,?_,?_⟩
  · rw [card_erase_of_mem vx]
    omega
  · rwa [insert_erase vx]
end Graver.Deletion

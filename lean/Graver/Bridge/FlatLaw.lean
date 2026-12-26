import Graver.Bridge.Lists

noncomputable section
namespace Graver.Deletion.Cone
open Spokes Complete Finset Divisor
open scoped Classical
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000
variable {n : ℕ} {X : Finset (Fin n)} {F B : Family (Edge n)}
  {v x : Fin n}

/-- The published smaller-flat input in the ambient labeling.
On an induced clique the counted edges are just the pairs of that clique.
The uncovered-edge and multiplicity terms have been collected. -/
def CofactorFlatLaw (n : ℕ) : Prop :=
  ∀ (F : Family (Edge n)) (U : Finset (Fin n)), U.card < n →
    (∀ e, onSet U e → (cofactor n).spans (induced F U) e → F e) →
    let T := bodies F U
    BodyGraph.OrderedCover T ∧
    cofactor n (induced F U) + (∑ b ∈ T, (Variation.edges (endpoints F) b).card) + 6 * T.card =
      size (induced F U) + 3 * (∑ b ∈ T, b.card)

theorem smaller (h : FirstFailure n) (flat : FlatAt B x F X v)
    (law : CofactorFlatLaw n) : SmallerFlat F x := by
  have localLaw (U : Finset (Fin n)) (sub : U ⊆ univ.erase x) :
      BodyGraph.OrderedCover (bodies F U) ∧ Formula F U := by
    have size := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at size
    have small : U.card < n := by have := first_large h; omega
    have iso (e) (he : induced F U e) := away.mp (on_mono sub e he.2)
    have same := h.isolated _ x iso
    have close (e) (he : onSet U e) (span : (cofactor n).spans (induced F U) e) : F e := by
      have old : oldPairs x e := on_mono sub _ he
      have plus := h.isolated (add (induced F U) e) x (by
        rintro f (hf|rfl)
        exact iso f hf
        exact away.mp old)
      apply flat.flat e old
      apply (spatial n).spans_mono (A:=induced F U) (fun _ a => a.1)
      unfold Spokes.Rank.spans
      rw [plus,same]
      exact span
    obtain ⟨order,rank⟩ := law F U small close
    refine ⟨order,?_⟩
    unfold Formula
    rw [same]
    exact rank
  exact ⟨(localLaw _ Subset.rfl).1,fun U sub => (localLaw U sub).2⟩

end Graver.Deletion.Cone

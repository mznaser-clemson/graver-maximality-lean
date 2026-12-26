import Graver.Bridge.Incident
import Graver.Bridge.Estimate

noncomputable section
namespace Graver.Deletion.Cone
open Spokes Complete Finset Divisor Divisor.Variation
open scoped Classical
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

variable {n : ℕ} {U W X b c : Finset (Fin n)} {F B : Family (Edge n)}
  {v x i : Fin n} {S : Finset (Finset (Fin n))}


theorem avoids (h : FirstFailure n) (basis : Witness B) (low : valence B x = 5)
    (flat : FlatAt B x F X v) (mb : b ∈ bodies F (univ.erase x)) :
    ¬ neighbors B x ⊆ b := by
  intro hsub
  have sub : incl (filled B x) F := by
    rintro e (old|edge)
    · exact flat.keep _ old
    · exact (mem.mp mb).2.2.1 _ (on_mono hsub e edge)
  have le : bars (oldPairs x) ≤ bars F := by
    rw [← neighbor_full h basis low]
    exact rows_mono _ sub
  have hi : spatial n (oldPairs x) ≤ spatial n F := Submodule.finrank_mono le
  have dim := dimension flat.sub
  rw [flat.line] at dim
  omega

theorem ids_eq {p : Slot n → ℝ} (D : Anchors p v) (low : valence B x = 5)
    (nbr : ∀ i, D.ids i ∈ neighbors B x) : univ.image D.ids = neighbors B x := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr (fun i _ => nbr i)
  rw [card_neighbors,low,card_image_of_injective _ D.ids_inj,card_univ]
  simp

theorem total_rank (flat : FlatAt B x F X v) (rank : Formula F (univ.erase x)) :
    BodyGraph.BodyRank F (bodies F (univ.erase x)) := by
  let T := bodies F (univ.erase x)
  have e : induced F (univ.erase x) = F := by
    funext f
    exact propext ⟨fun h => h.1,fun h => ⟨h,flat.sub _ h⟩⟩
  change spatial n (induced F (univ.erase x)) + (∑ b ∈ T, (Variation.edges (endpoints F) b).card)
    + 6 * T.card = size (induced F (univ.erase x)) + 3 * (∑ b ∈ T, b.card) at rank
  rw [e,edge_count] at rank
  have sum : (∑ b ∈ T, (3 * b.card - 6)) + 6 * T.card = 3 * (∑ b ∈ T, b.card) := by
    rw [mul_comm 6,← smul_eq_mul,← sum_const,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro b hb
    have := (mem.mp hb).1
    omega
  have all := card_sdiff_add_card_eq_card (subset_univ (T.biUnion (Variation.edges (endpoints F))))
  rw [card_univ] at all
  have eq : Fintype.card (BodyGraph.Idx F) = size F := by
    simpa [size,BodyGraph.Idx] using Fintype.card_subtype F
  rw [eq] at all
  unfold BodyGraph.BodyRank
  dsimp only [T] at *
  omega

structure SmallerFlat (F : Family (Edge n)) (x : Fin n) : Prop where
  order : BodyGraph.OrderedCover (bodies F (univ.erase x))
  formula : ∀ U ⊆ univ.erase x, Formula F U

theorem lists {p : Slot n → ℝ} (gen : AlgebraicIndependent ℚ p)
    (h : FirstFailure n) (basis : Witness B) (low : valence B x = 5)
    (flat : FlatAt B x F X v) (smaller : SmallerFlat F x)
    (D : Anchors p v) (nbr : ∀ i, D.ids i ∈ neighbors B x) : D.Lists F := by
  have rank := total_rank flat (smaller.formula _ Subset.rfl)
  let T := bodies F (univ.erase x)
  have big (b) (hb : b ∈ T) : 3 ≤ b.card := (show 3 ≤ 5 by decide).trans (mem.mp hb).1
  have cl (b) (hb : b ∈ T) : incl (onSet b) F := (mem.mp hb).2.2.1
  refine ⟨bodySet T,BodyGraph.splits_of_rank gen (by have := first_large h; omega)
    big cl smaller.order rank,?_⟩
  apply BodyGraph.graph_onto_from_rank gen D.ids D.ids_inj (by simp) _ big cl smaller.order rank
  · exact fun _ sub _ hi => incident_bound flat smaller.formula sub hi
  · rw [ids_eq D low nbr]
    exact fun _ hb => avoids h basis low flat hb

end Graver.Deletion.Cone

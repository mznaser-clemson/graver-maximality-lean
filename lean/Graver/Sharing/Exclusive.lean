import Graver.Sharing.Two
import Graver.Twin.Gain

noncomputable section
namespace Graver.Sharing
open Spokes Complete Finset Twin
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {i j v : Fin n}

def adjacentA (B : Family (Edge n)) (v : Fin n) :=
  (affineLows B).filter (fun i => v ∈ neighbors B i)

def Exclusive (B : Family (Edge n)) : Prop :=
  ∀ v, valence B v ≤ 7 → ∀ i ∈ adjacentA B v, ∀ j ∈ adjacentA B v,
    neighbors B i = neighbors B j

theorem exclusive (ext : Comparison.XandV) (law : Deletion.Cone.CofactorFlatLaw n)
    (h : FirstFailure n) (best : Best (typeCount affineLows) (twinScore affineLows) B) :
    Exclusive B := by
  intro v small i mi j mj
  obtain ⟨ai,vi⟩ := mem_filter.mp mi
  obtain ⟨aj,vj⟩ := mem_filter.mp mj
  obtain ⟨li,hi⟩ := (low_iff _ _).mp ai
  obtain ⟨lj,hj⟩ := (low_iff _ _).mp aj
  by_contra ne
  rcases le_total (group B i).card (group B j).card with ij|ji
  · have high := two_affine law h best.1 li hi lj hj vi vj
      (gain_one_of_mem ext h best aj ai (Ne.symm ne) ij)
    omega
  have high := two_affine law h best.1 lj hj li hi vj vi
    (gain_one_of_mem ext h best ai aj ne ji)
  omega

theorem local_bound (w : Witness B) (ex : Exclusive B) (d : valence B v ≤ 7) :
    (adjacentA B v).card ≤ 4 := by
  by_cases h : (adjacentA B v).Nonempty
  · obtain ⟨i,hi⟩ := h
    have sub : adjacentA B v ⊆ group B i :=
      fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,ex v d j hj i hi⟩
    exact (card_le_card sub).trans (group_bound w ((low_iff _ _).mp (mem_filter.mp hi).1).1)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  decide

end Graver.Sharing

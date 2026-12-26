import Graver.Mixed.Affine
import Graver.Mixed.Other
import Graver.Mixed.FreeStar
import Graver.Distribution.Free

/-! # The mixed pivot bound, including the degree-eight case -/
noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution Twin
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {B : Family (Graver.Edge n)} {x c j v : Fin n}
    {M : Fin n → Finset (Fin n)}

theorem adjacent_L (xv : x ≠ v) :
    neighbors (L B x c v) v = (neighbors B v).erase x := by
  rw [← deleted_neighbors xv]
  apply Subset.antisymm
  · intro i hi
    obtain ⟨ne,e,hj|hj,hk,ht⟩ := (One.graph_adj _ _ _).mp hi
    · exact (One.graph_adj _ _ _).mpr ⟨ne,e,hj,hk,ht⟩
    exact ((mem_erase.mp (inside hj hk)).1 rfl).elim
  exact Comparison.neighbor_mono (fun _ m => .inl m) _

theorem counted (b : Witness B) (sel : ∀ i, Selected B i (M i))
    (hj : j ∈ senders M v ∪ adjacentA B v) :
    valence B j = 5 ∧ v ∈ neighbors B j := by
  rcases mem_union.mp hj with e|e
  · have test := pivot_at (sel j) (sending.mp e)
    exact ⟨test.1,(pair_info b (sel j) test).2.1 (sending.mp e)⟩
  obtain ⟨h,m⟩ := mem_filter.mp e
  exact ⟨((low_iff _ _).mp h).1,m⟩

theorem count_bound (sel : ∀ i, Selected B i (M i))
    (bound : (((senders M v ∪ adjacentA B v).erase x).erase c).card ≤ 3) :
    (senders M v).card + (adjacentA B v).card ≤ 5 := by
  have dis : Disjoint (senders M v) (adjacentA B v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    exact ((low_iff _ _).mp (mem_filter.mp hu).1).2 (pivot_at (sel i) (sending.mp hi)).2
  rw [← card_union_of_disjoint dis]
  have y := pred_card_le_card_erase (s:=senders M v ∪ adjacentA B v) (a:=x)
  have z := pred_card_le_card_erase (s:=(senders M v ∪ adjacentA B v).erase x) (a:=c)
  omega

theorem cap (ext : Comparison.XandV) (h : FirstFailure n) (b : Witness B)
    (sel : ∀ i, Selected B i (M i)) (high : ∀ i ∈ M c, 6 ≤ valence B i)
    (cm : v ∈ M c) (low : valence B x = 5) (a : ¬ HasPivot B x) (vx : v ∈ neighbors B x)
    (eight : valence B v = 8) (two : loss B x c v = 2)
    (eq : spatial _ (retainedFlat B x c v) = spatial _ (Hplus B x c v))
    (gap : spatial _ (L B x c v) = spatial _ (Hplus B x c v) + 6) :
    (senders M v).card + (adjacentA B v).card ≤ 5 := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
    have pivot := pivot_at (sel c) cm
    have vc := (pair_info b (sel c) pivot).2.1 cm
    have xc := outside h b low a pivot.1
    have off : incl (L B x c v) (oldPairs x) := fun e m => Sharing.old xc e (smaller e m)
    have retained : incl (onSet ((neighbors B c).erase v)) (retainedFlat B x c v) :=
      fun e m => ⟨sub_close off e (.inr m),fun t => (mem_erase.mp (inside m t)).1 rfl⟩
    obtain ⟨s⟩ := makeSeries h b pivot.1 vc xc two eq
    obtain ⟨E,hE⟩ := tetra_basis (n+1)
    obtain ⟨w,hw,⟨p⟩⟩ := makePencil h b s hE (sel c) cm retained
    have xv := ((One.graph_adj _ _ _).mp vx).1
    have seven : valence (L B x c v) v = 7 := by
      rw [← card_neighbors,adjacent_L xv,card_erase_of_mem (Distribution.flip vx),card_neighbors,eight]
    let S := ((senders M v ∪ adjacentA B v).erase x).erase c
    have inc : incl (without B x) (L B x c v) := fun _ m => .inl m
    have sub : S ⊆ neighbors (L B x c v) v := by
      intro i hi
      obtain ⟨ix,hi'⟩ := mem_erase.mp (mem_erase.mp hi).2
      rw [adjacent_L xv]
      exact mem_erase.mpr ⟨ix,Distribution.flip (counted b sel hi').2⟩
    apply count_bound (c:=c) (x:=x) sel
    apply Distribution.free_count seven (by rw [delL]; exact gap) sub
    intro j hj
    obtain ⟨jc,hj'⟩ := mem_erase.mp hj
    obtain ⟨jx,inU⟩ := mem_erase.mp hj'
    obtain ⟨lj,vj⟩ := counted b sel inU
    have xj := outside h b low a lj
    have out := apart b (sel c) cm high lj vj
    have out' : c ∉ neighbors B j := fun g => out (Distribution.flip g)
    have jw : j ≠ w := fun e => out (e ▸ hw)
    have same := enlarged (B:=B) (c:=c) (v:=v) jx.symm xj (fun t => out (mem_erase.mp t).2)
    apply free_star ext h b low a lj jx inc off same
    apply missing xj
    intro sub'
    rcases mem_union.mp inU with send|aff
    · exact p.no_other hE h b (sel j) (sending.mp send) jc jw out' sub'
    exact p.no_affine hE h b lj ((low_iff _ _).mp (mem_filter.mp aff).1).2 vj out' sub'

theorem mixed_bound (law : ∀ n, Comparison.FlatFormula n) (h : FirstFailure n) (b : Witness B)
    (sel : ∀ i, Selected B i (M i)) (single : ∀ i, ∀ v ∈ M i, 6 ≤ valence B v)
    (v : Fin n) (m : 0 < (senders M v).card) (t : 0 < (adjacentA B v).card) :
    8 ≤ valence B v ∧ (valence B v = 8 → (senders M v).card + (adjacentA B v).card ≤ 5) := by
  obtain ⟨c,hc⟩ := card_pos.mp m
  obtain ⟨x,hx⟩ := card_pos.mp t
  obtain ⟨xa,vx⟩ := mem_filter.mp hx
  obtain ⟨low,a⟩ := (low_iff _ _).mp xa
  have cm := sending.mp hc
  have pivot := pivot_at (sel c) cm
  have ne : c ≠ x := fun eq => a (eq ▸ pivot.2)
  have gain := Several.pivot_gain h b pivot.1 low ne (outside h b low a pivot.1) pivot.2
  obtain ⟨d,eq⟩ := lower (law n).smaller h b (sel c) cm low a vx gain
  refine ⟨d,fun eight => ?_⟩
  obtain ⟨two,same,gap⟩ := eq eight
  exact cap (Comparison.xandv_of_formula law) h b sel (single c) cm low a vx eight two same gap

end Graver.Mixed

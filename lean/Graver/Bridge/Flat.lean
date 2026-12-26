import Graver.Bridge.Interpolation

/-! The flat used in Sections 5 and 6. All label sets and edges are
on the original vertex set, leaving the omitted center isolated. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset Filter Topology Submodule
open Graver.Placement Divisor

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1100000

variable {n : ℕ} {X : Finset (Fin n)} {F B : Family (Edge n)}
  {v x : Fin n} {p : Slot n → ℝ}

structure FlatAt (B : Family (Edge n)) (x : Fin n) (F : Family (Edge n))
    (X : Finset (Fin n)) (v : Fin n) : Prop where
  sub : incl F (oldPairs x)
  keep : incl (without B x) F
  flat : ∀ e, oldPairs x e → (spatial n).spans F e → F e
  line : finrank (FieldAt n) (Motions F (oldPairs x)) = 1
  old : v ∈ univ.erase x
  inside : X ⊆ (univ.erase x).erase v
  big : 3 ≤ X.card
  clique : incl (onSet (insert v X)) F

namespace Anchors
variable (D : Anchors p v)

theorem extend_at (flat : FlatAt B x F X v) (nbr : ∀ i, D.ids i ∈ neighbors B x)
    (interp : Interpolates B x p)
    {w : Slot n → ℝ} (hw : w ∈ pinnedKernel (PinnedSystem (univ.erase x) X F v) p) :
    ∀ i, D.fieldOp w (D.five (columnAt p v) i) = field p w (D.ids i) := by
  obtain ⟨M,e⟩ := physical_interpolation interp _ (self p w)
    (fun _ h => pin_zero hw (flat.keep _ h))
  have eq : D.fieldOp w = M := by
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := D.L.surjective z
    rw [← LinearEquiv.coe_coe,expand D.L.toLinearMap u,map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,map_smul,LinearEquiv.coe_coe,D.cols,D.at_anchor,e (D.a i) (nbr (some i))]
    rfl
  intro i
  rw [eq,← D.cols_ids,e _ (nbr i)]

theorem cover_flat (gen : AlgebraicIndependent ℚ p)
    (flat : FlatAt B x F X v) (nbr : ∀ i, D.ids i ∈ neighbors B x)
    (interp : Interpolates B x p)
    {w : Slot n → ℝ} (hw : w ∈ pinnedKernel (PinnedSystem (univ.erase x) X F v) p) (nw : w ≠ 0)
    (i j : Option (Fin 4)) (h : ¬ D.rate w (columnAt p v) i j ≠ 0) (ne : i ≠ j) :
    ∃ a, endpoints F a = (D.ids i,D.ids j) ∨ endpoints F a = (D.ids j,D.ids i) := by
  have sub : insert v X ⊆ univ.erase x :=
    insert_subset flat.old (fun _ h => (mem_erase.mp (flat.inside h)).2)
  have big := le_trans flat.big (card_le_card (subset_insert v X))
  have mem (k) : D.ids k ∈ univ.erase x :=
    mem_erase.mpr ⟨fun eq => off_neighbors (B:=B) (v:=x) (eq ▸ nbr k),mem_univ _⟩
  have zero : Stress.rate (columnAt p) (field p w) (D.ids i) (D.ids j) = 0 := by
    rw [Stress.rate,LinearMap.sub_apply,map_sub,map_sub,self,self]
    have e := not_not.mp h
    rw [rate,D.extend_at flat nbr interp hw,D.extend_at flat nbr interp hw,
      ← D.cols_ids,← D.cols_ids] at e
    simpa using e
  rcases lt_or_gt_of_ne (D.ids_inj.ne ne) with lt|gt
  · let f : Edge n := ⟨(D.ids i,D.ids j),lt⟩
    have onU : oldPairs x f := ⟨mem _,mem _⟩
    have cl := closed_pair gen flat.sub flat.line sub big flat.clique hw nw onU zero
    exact ⟨⟨f,flat.flat f onU cl⟩,.inl rfl⟩
  · let f : Edge n := ⟨(D.ids j,D.ids i),gt⟩
    have onU : oldPairs x f := ⟨mem _,mem _⟩
    rw [Stress.rate_swap] at zero
    have cl := closed_pair gen flat.sub flat.line sub big flat.clique hw nw onU zero
    exact ⟨⟨f,flat.flat f onU cl⟩,.inr rfl⟩

end Anchors
end Graver.Deletion

import Graver.Mover.Single

/-! # Output of the two-center argument at a specified pivot -/
noncomputable section
namespace Graver.PairBase
open Spokes Bridge Mover Finset
open scoped Classical

def Pair {n : ℕ} (B : Family (Edge n)) (i b : Fin n) (k l : Label B i) : Prop :=
  ∃ (x y : Label B i) (s : FieldAt n),
    x ≠ y ∧ x.val ∈ anchors k l ∧ y.val ∈ anchors k l ∧ s ≠ 0 ∧
    Site (W B i) (anchors k l) i k.val l.val s ∧
    (∀ u ∈ velocities (Stack.doubleDelete B i b), ∀ z ∈ ({x.val,y.val} : Finset _),
      pairRate k.val z u = s * pairRate l.val z u) ∧
    (∀ s t, ∃ u ∈ velocities (without B i),
      pairRate k.val x.val u = s ∧ pairRate k.val y.val u = t)

end Graver.PairBase

import Graver.Mover.Single
import Graver.Distribution.Move

/-! # The anchor identities and the two common pins -/
noncomputable section
namespace Graver.Star
open Spokes Complete Finset Bridge
open scoped Classical

variable {n : ℕ}

def Input (B : Family (Edge n)) (k : Fin n) (S : Finset (Fin n)) : Prop :=
  ∃ a ∈ S, ∃ (q : Chart B a) (l : Label B a) (hk : k ∈ neighbors B a)
    (x y : Label B a) (s : FieldAt n),
    PivotData q ⟨k,hk⟩ l ∧ x ≠ y ∧
    x.val ∈ Mover.anchors ⟨k,hk⟩ l ∧ y.val ∈ Mover.anchors ⟨k,hk⟩ l ∧ s ≠ 0 ∧
    (∀ u ∈ velocities (meet B (retained touches (fun j => j ∈ S))),
      ∀ z ∈ ({x.val,y.val} : Finset _), pairRate k z u = s * pairRate l.val z u) ∧
    (∀ s t, ∃ u ∈ velocities (without B a), pairRate k x.val u = s ∧ pairRate k y.val u = t)

def Pins (B : Family (Edge n)) (a k x y : Fin n) : Prop :=
  ∃ p q : Fin n, p ≠ q ∧ k ≠ p ∧ k ≠ q ∧ x ≠ y ∧
    x ∉ ({k,p,q} : Finset _) ∧ y ∉ ({k,p,q} : Finset _) ∧
    a ∉ ({k,p,q,x,y} : Finset _) ∧
    (∀ u ∈ velocities (without B a), pairRate x y u = 0 ∧ pairRate k p u = 0 ∧
      pairRate k q u = 0 ∧ pairRate p q u = 0 ∧ ∀ z ∈ ({x,y} : Finset _),
      pairRate k z u = 0 → pairRate p z u = 0 ∧ pairRate q z u = 0)

end Graver.Star

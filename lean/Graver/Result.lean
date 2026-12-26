import Graver.One
import Graver.Deletion.Circuit
import Graver.Payments

/-! Integration for the generic matrices. The equality at order ≤ 11
does not assume weak order. The all-orders result is conditional. -/
namespace Graver
open Spokes Deletion.Circuit
open scoped Classical
variable {n : ℕ}

theorem spatial_rules (n : ℕ) : LowRules (spatial n) touches (listing n) :=
  ⟨Zero.spatial_zero,One.oneExtension false,spatial_circuit⟩

theorem cofactor_rules (n : ℕ) : LowRules (cofactor n) touches (listing n) :=
  ⟨Zero.cofactor_zero,One.oneExtension true,cofactor_circuit⟩

theorem spatial_full (hn : 3 ≤ n) :
    spatial n (allEdges (Edge n)) + 6 = 3*n :=
  Complete.full (spatial_rules n) hn

theorem cofactor_full (hn : 3 ≤ n) :
    cofactor n (allEdges (Edge n)) + 6 = 3*n :=
  Complete.full (cofactor_rules n) hn

theorem FirstFailure.small (h : FirstFailure n) :
    ∀ E v, valence E v ≤ 4 → spatial n E = cofactor n E :=
  h.lowAgreement (spatial_rules n) (cofactor_rules n)

theorem FirstFailure.basis (h : FirstFailure n) (weak : ∀ E, spatial n E ≤ cofactor n E) :
    ∃ B : Family (Edge n), Witness B :=
  witness h weak h.small

theorem size_bound {r c : Spokes.Rank (Edge n)}
    (full : 3 ≤ n → c (allEdges (Edge n)) + 6 = 3*n)
    (small : ∀ A v, valence A v ≤ 4 → r A = c A)
    (E : Family (Edge n)) (gap : r E < c E) (hn : 2 ≤ n) : 12 ≤ n := by
  obtain ⟨B,free,top,bad⟩ := discrepancy_basis r c E gap
  have lower (v : Fin n) : 5 ≤ (graphOf B).degree v := by
    rw [degreeOf]
    by_contra! h
    exact bad.ne (small B v (by omega))
  have bound := (graphOf B).degree_lt_card_verts ⟨0,by omega⟩
  rw [Fintype.card_fin] at bound
  have := lower ⟨0,by omega⟩
  have card := full (by omega)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => lower v)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      SimpleGraph.sum_degrees_eq_twice_card_edges, sizeOfGraph] at total
  omega

theorem first_large (h : FirstFailure n) : 12 ≤ n := by
  obtain ⟨E,gap⟩ := h.1
  rcases lt_or_gt_of_ne gap with g|g
  · exact size_bound cofactor_full h.small E g (nontrivial_order h)
  · exact size_bound spatial_full (fun A v hv => (h.small A v hv).symm) E g (nontrivial_order h)

theorem through_eleven (hn : n ≤ 11) (E : Family (Edge n)) : spatial n E = cofactor n E := by
  classical
  by_contra ne
  have h : ∃ k, ∃ F, spatial k F ≠ cofactor k F := ⟨n,E,ne⟩
  have first : FirstFailure (Nat.find h) := by
    refine ⟨Nat.find_spec h,?_⟩
    intro m hm A
    by_contra he
    exact Nat.find_min h hm ⟨A,he⟩
  have lo := first_large first
  have hi := Nat.find_min' h (show ∃ F, spatial n F ≠ cofactor n F from ⟨E,ne⟩)
  omega

/-- An implied triangle on three actual neighbors, evaluated in the
spatial closure of the original basis. -/
def HasPivot (B : Family (Edge n)) (v : Fin n) : Prop :=
  ∃ T : Finset (Fin n), T.card = 3 ∧ T ⊆ (graphOf B).neighborFinset v ∧
    ∀ e, Complete.onSet T e → (spatial n).spans B e

noncomputable def affineLows (B : Family (Edge n)) :=
  Finset.univ.filter fun v => valence B v = 5 ∧ ¬ HasPivot B v

def WeakOrder : Prop := ∀ n E, spatial n E ≤ cofactor n E

/-- Missing construction in Sections 3–9. -/
def GeometricStep : Prop := ∀ n, FirstFailure n → ∀ B : Family (Edge n),
  Best (typeCount affineLows) (twinScore affineLows) B → Nonempty (Routing B)

theorem conditional_equality (weak : WeakOrder) (geometry : GeometricStep) : RankEquality :=
  from_geometry weak spatial_rules cofactor_rules (fun _ => affineLows) geometry
end Graver


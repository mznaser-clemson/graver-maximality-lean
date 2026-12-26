import Graver.Maximality

/-! Named consequences with the cofactor flat formula supplied by the
formal proof. The deletion bound is proved using the local argument,
without invoking the contradiction in Graver.rank_equality. -/
namespace Graver
open Spokes Complete Finset Deletion Deletion.Cone Divisor Module
open scoped Classical
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
variable {n : ℕ} {X : Finset (Fin n)} {F B : Family (Edge n)} {v x : Fin n}

theorem deletion_bound (h : FirstFailure n) (basis : Witness B) (low : valence B x = 5)
    (a : ¬ HasPivot B x) (hv : v ∈ neighbors B x)
    (sub : incl F (oldPairs x)) (keep : incl (without B x) F)
    (flat : ∀ e, oldPairs x e → (spatial n).spans F e → F e)
    (line : finrank (FieldAt n) (Motions F (oldPairs x)) = 1)
    (old : X ⊆ univ.erase x) (vx : v ∈ X) (big : 4 ≤ X.card) (clique : incl (onSet X) F) :
    spatial n (without F v) + 6 ≤ spatial n F :=
  proposition_six_one (cofactor_formula n).smaller h basis low a hv sub keep flat line old vx big clique

theorem spatial_formula (F : Family (Edge n)) (U : Finset (Fin n))
    (closed : ∀ e, onSet U e → (spatial n).spans (induced F U) e → F e) :
    let T := bodies F U
    BodyGraph.OrderedCover T ∧
    spatial n (induced F U) + (∑ b ∈ T, (Variation.edges (endpoints F) b).card) + 6 * T.card =
      size (induced F U) + 3 * (∑ b ∈ T, b.card) := by
  have eq : spatial n = cofactor n := by
    cases h : spatial n with
    | mk p a b c d =>
      cases k : cofactor n with
      | mk q e f g i =>
        have pq : p = q := funext (fun E => by have t := ranks n E; rw [h,k] at t; exact t)
        subst q
        rfl
  rw [eq] at closed
  simp only [eq]
  exact cofactor_formula n F U closed

end Graver

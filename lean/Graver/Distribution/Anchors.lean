import Graver.Mixed.Cap
import Graver.Mover.Finish
import Graver.Star.Pins
import Graver.Several.NoPins
/-! Compose the single-pivot, mixed and common-pin arguments
with the checked distribution theorem. -/
namespace Graver.Distribution
open Spokes Finset Comparison Sharing
variable {n : ℕ} {B : Family (Edge n)}

def Anchors : Prop :=
  ∀ n, FirstFailure n → ∀ B : Family (Edge n), Opt B →
    ∀ M : Fin n → Finset (Fin n), (∀ i, Selected B i (M i)) → ∀ k,
      2 ≤ (senders M k).card → Star.Input B k (senders M k)

theorem many_of_anchors (ext : XandV) (anchor : Anchors) : Many := by
  intro n h B best M s k m
  by_contra! small
  have sites (i) (hi : i ∈ senders M k) : valence B i = 5 ∧ k ∈ neighbors B i := by
    have test := pivot_at (s i) (sending.mp hi)
    exact ⟨test.1,(pair_info best.1 (s i) test).2.1 (sending.mp hi)⟩
  obtain ⟨a,ha,x,y,p,ind⟩ := Star.pins ext h best.1 sites (by omega) (anchor n h B best M s k m)
  exact Several.pins_false h best.1 (sites a ha).1 p ind

theorem mixed_of_law (law : ∀ n, FlatFormula n) : Mixed := by
  intro n h B best M sel
  have one := Mover.selected_single (xandv_of_formula law) n h B best M sel
  exact Graver.Mixed.mixed_bound law h best.1 sel
    (fun i v m => le_trans (by decide : 6 ≤ 7) (one i v m))

theorem from_anchors (law : ∀ n, FlatFormula n) (anchor : Anchors) (sixth : Six) :
    RankEquality :=
  equality law (Mover.selected_single (xandv_of_formula law))
    (many_of_anchors (xandv_of_formula law) anchor) (mixed_of_law law) sixth

end Graver.Distribution

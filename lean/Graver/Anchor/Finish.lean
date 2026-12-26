import Graver.Anchor.Induct

/-! Several pivots moving the same vertex have the required two common anchor identities. -/
namespace Graver.Distribution
open Spokes Finset Comparison Anchor Sharing

theorem anchor_identities (ext : XandV) : Anchors := by
  intro n h B best M sel k many
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    have mv (a) (m : a ∈ senders M k) := sending.mp m
    have lo : Lows B (senders M k) := fun a m => (pivot_at (sel a) (mv a m)).1
    have one := Mover.selected_single ext _ h B best M sel
    have ap : Apart B (senders M k) := by
      intro a ma b mb
      exact Graver.Mixed.apart best.1 (sel a) (mv a ma)
        (fun i mi => le_trans (by decide : 6 ≤ 7) (one a i mi)) (lo b mb)
        ((pair_info best.1 (sel b) (pivot_at (sel b) (mv b mb))).2.1 (mv b mb))
    obtain ⟨a,ma,L,pass⟩ := shared ext h best.1 sel lo ap mv many
    exact ⟨a,ma,L.q,L.l,L.hk,L.x,L.y,L.s,L.pv,L.ne,L.hx,L.hy,L.nz,pass,L.onto⟩

theorem many_movers (ext : XandV) : Many :=
  many_of_anchors ext (anchor_identities ext)

theorem from_six (law : ∀ n, FlatFormula n) (sixth : Six) : RankEquality :=
  from_anchors law (anchor_identities (xandv_of_formula law)) sixth

end Graver.Distribution

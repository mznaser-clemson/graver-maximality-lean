import Graver.Boundary.Minimal
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000
open CofactorFan

variable {P : Trace T}
theorem deletion_gain (free : cofactor n G = size G) (u : Fin n) :
    cofactor n G = cofactor n (without G u) + valence G u := by
  have := extend_size (cofactor n) (without G u) (B:=G) (fun _ m => m.1)
  have := rank_bound (cofactor n) (without G u)
  have := Graver.partition G u
  omega

theorem no_clique (free : cofactor n G = size G)
    (sub : S ⊆ neighbors G u) (card : S.card = 4) :
    ∃ e, onSet S e ∧ ¬ (cofactor n).spans (without G u) e := by
  by_contra! closed
  have four : valence (keep G u S) u = 4 := by rw [← card_neighbors,keep_neighbors sub,card]
  have prior : priorRigid (cofactor n) touches (keep G u S) u := by
    intro e he
    rw [keep_old]
    apply closed
    have hit (a) (ha : touches e a) : a ∈ S := by
      rw [← keep_neighbors sub]
      exact (One.graph_adj _ _ _).mpr (he.2 a ha)
    exact ⟨hit _ (.inl rfl),hit _ (.inr rfl)⟩
  have cap := (cofactor_rules n).four_closed (Finset.nodup_toList _)
    (by simp [listing]) four prior
  have old : without (keep G u S) u = without G u := keep_old G u S
  have low := extend_size (cofactor n) (keep G u S) (B:=G) (fun _ h => h.1)
  have high := rank_bound (cofactor n) (keep G u S)
  have more := deletion_gain (G:=keep G u S) (by omega) u
  rw [keep_old] at cap
  rw [old] at more
  omega

theorem away (out : u ∉ T) :
    without (join G (onSet T)) u = join (without G u) (onSet T) := by
  funext e
  have : onSet T e → ¬ touches e u := fun h t => out (inside h t)
  apply propext
  change (G e ∨ onSet T e) ∧ ¬ touches e u ↔ (G e ∧ ¬ touches e u) ∨ onSet T e
  tauto

theorem near_eq (out : u ∉ T) :
    neighbors (join G (onSet T)) u = neighbors G u := by
  apply Subset.antisymm _ (neighbor_mono (fun _ m => .inl m) u)
  intro i m
  obtain ⟨ne,e,h,t,s⟩ := (One.graph_adj _ _ _).mp m
  exact (One.graph_adj _ _ _).mpr ⟨ne,e,h.resolve_right (fun a => out (inside a t)),t,s⟩

theorem at_least_four (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T) :
    4 ≤ valence G u := by
  by_contra! d
  have deg : valence (join G (onSet T)) u = valence G u := by
    rw [← card_neighbors,near_eq out,card_neighbors]
  have base := (cofactor_rules n).zeroExtension (join G (onSet T)) u (show valence (join G (onSet T)) u ≤ 3 by omega)
  change price T G = cofactor n (without (join G (onSet T)) u) + valence (join G (onSet T)) u at base
  rw [away out] at base
  have high := c.upper
  have prior := initial c m out
  have := deletion_gain c.free u
  unfold price at *
  omega

end Graver.Boundary

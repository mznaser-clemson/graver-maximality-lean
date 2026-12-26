import Graver.Boundary.Low
import Graver.CofactorFan.ExtraFacts

/-! A prescribed nonzero line of rates on a six-vertex boundary.
The extra equations on the boundary annihilate that line. -/
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 950000
open CofactorFan

def price (T : Finset (Fin n)) (G : Family (Graver.Edge n)) :=
  cofactor n (join G (onSet T))

structure Trace (T : Finset (Fin n)) where
  six : T.card = 6
  test : Family (Graver.Edge n) → ℕ
  present : Family (Graver.Edge n) → Prop
  restrict : ∀ {A B}, incl A B → present B → present A
  limit : ∀ G, present G → size (induced G T) ≤ 9
  tariff : ∀ G, price T G ≤ test G + 1
  exactCost : ∀ G, present G ↔ price T G = test G + 1
  matrix : ∀ v ∉ T, ∃ A : Extra v, test = A.rank

structure Case (P : Trace T) (G : Family (Graver.Edge n)) : Prop where
  free : cofactor n G = size G
  core : 9 ≤ size (induced G T)
  ok : P.present G
  upper : price T G ≤ cofactor n G + 2

theorem three {P : Trace T} (free : cofactor n G = size G) (core : 9 ≤ size (induced G T)) :
    price T G ≤ cofactor n G + 3 := by
  have h := (cofactor n).submod G (onSet T)
  have m := extend_size (cofactor n) (meet G (onSet T)) (B:=G) (fun _ m => m.1)
  rw [Complete.formula (cofactor_rules n), P.six] at h
  norm_num at h
  unfold induced at core
  unfold price
  omega

theorem larger {P : Trace T} (c : Case P G) : ¬ active G ⊆ T := by
  intro sub
  have eq : induced G T = G := by
    funext e
    exact propext ⟨And.left,fun m => ⟨m,sub (endpoints _ m).1,sub (endpoints _ m).2⟩⟩
  have le := P.limit G c.ok
  rw [eq,← c.free] at le
  have low : cofactor n (onSet T) ≤ price T G :=
    (cofactor n).mono (fun _ m => .inr m)
  rw [Complete.formula (cofactor_rules n),P.six] at low
  norm_num at low
  have := c.upper
  omega

theorem local_low {P : Trace T} (c : Case P G) :
    ∃ u ∈ active G, u ∉ T ∧ valence G u ≤ 5 := by
  obtain ⟨i,m⟩ := sdiff_nonempty.mpr (larger c)
  have off := (mem_sdiff.mp m).2
  obtain ⟨A,mat⟩ := P.matrix i off
  have lo : cofactor n G ≤ A.rank G :=
    Submodule.finrank_mono (show rows (FieldAt n) (Zero.row true) G ≤ A.system G from le_sup_right)
  have eq := (P.exactCost G).mp c.ok
  rw [mat] at eq
  apply outside_low c.free P.six c.core (larger c)
  change cofactor n G < price T G
  omega
end Graver.Boundary

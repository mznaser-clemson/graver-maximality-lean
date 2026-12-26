import Graver.SixBridge.Graph
import Graver.Mover.Install
/-! # Solving the stack at the missing vertex restores a graph motion -/
noncomputable section
namespace Graver.SixBridge
open Spokes Complete Finset Module Bridge Generic Stack Recipients Isolated Spatial
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {G F : Family (Edge n)} {i v : Fin n} {A B : Finset (Fin n)}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

open Mover (Full full_iff functional rel vel vel_eq)

theorem evaluate_augment {a b : Fin n} {V : Aug n} (h : P a V = 0) :
    P b V = rel b a ⬝ᵥ (fun j => V (some j)) := by
  rw [P_apply] at h ⊢
  simp only [rel,dotProduct,Pi.sub_apply,sub_mul,sum_sub_distrib]
  linear_combination h

theorem restore (vi : v ∈ neighbors G i) {u : Velocity n} (hu : u ∈ velocities (doubleDelete G i v))
    (f : DualCol n) (hz : f (P v) = 0)
    (tests : ∀ b : second G i v, P v (augment b.val u) + f (P b.val) = 0) :
    ∃ t ∈ velocities (without G i), ∀ e, completeRest i v e → t (loadRow e) = u (loadRow e) := by
  obtain ⟨z,rfl⟩ := (Module.evalEquiv (FieldAt n) (Aug n)).surjective f
  change P v z = 0 at hz
  let w := (functional n).symm u
  have old : w ∈ Full (without (without G i) v) ∅ := by
    rw [full_iff]
    exact ⟨by simpa [w] using hu,fun _ h => (not_mem_empty _ h).elim⟩
  have ne := ((One.graph_adj _ _ _).mp vi).1
  have star (b) (hb : b ∈ neighbors (without G i) v) :
      rel v b ⬝ᵥ ((fun j => z (some j)) - vel w b) = 0 := by
    rw [deleted_neighbors ne] at hb
    have t : P v (augment b u) + P b z = 0 := tests ⟨b,hb⟩
    have diag : P b (augment b u) = 0 := by rw [P_apply];exact Bridge.diagonal _ _
    rw [evaluate_augment diag,evaluate_augment hz,show rel b v = -rel v b from by simp [rel],
      neg_dotProduct] at t
    rw [dotProduct_sub]
    change rel v b ⬝ᵥ (fun j => z (some j)) - rel v b ⬝ᵥ (fun j => augment b u (some j)) = 0
    linear_combination -t
  obtain ⟨d,hd,_,eq⟩ := Mover.install old (not_mem_empty _) _ star
  refine ⟨_,(full_iff.mp hd).1,fun e he => ?_⟩
  have o (a) (ha : a ∈ remain i v) : component (functional n d) a = component u a :=
    (vel_eq _ _).trans (eq _ ((rest_iff _).mp ha).2)
  rw [← pair_value,← pair_value]
  simp only [pairRate,o _ he.1,o _ he.2]

namespace Data
variable (D : Data G i v)

theorem extension (w : Space n) (z : DualCol n)
    (bars : ∀ b, D.M b w (P v) = z (P b.val)) (diag : D.Q w (P v) (P v) = 2 * z (P v)) :
    w ∈ D.E := by
  let f := (D.N.flip (P v)).flip w - z
  have hz : f (P v) = 0 := by
    change D.N (P v) (P v) w - z (P v) = 0
    rw [D.q_apply] at diag
    linear_combination diag / 2
  have test (b : second G i v) : P v (augment b.val (D.q.move w)) + f (P b.val) = 0 := by
    change D.U b.val (P v) w + (D.N (P b.val) (P v) w - z (P b.val)) = 0
    rw [← bars,D.m_apply]
    ring
  obtain ⟨u,hu,eq⟩ := restore D.iv (D.q.moves w) f hz test
  have e := D.extend_read u hu
  rwa [D.q.read_equal eq,D.q.values] at e

theorem joint (w : Space n) (hz : D.Q w = 0) (zero : ∀ b, D.M b w = 0) : w = 0 :=
  D.faithful (D.extension w 0 (by simp [zero]) (by simp [hz])) hz

end Data
end Graver.SixBridge

import Graver.Recipients.Cross

/-! Rates of internal pairs on the second list for arbitrary motions. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ}

def InternalRates (F : Family (Edge n)) (A B : Finset (Fin n))
    {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
    (Q : W →ₗ[FieldAt n] Form n) (c : B → FieldAt n)
    (d : W →ₗ[FieldAt n] DualCol n) : Prop :=
  ∀ w : W, ∃ u ∈ velocities F,
    (∀ a ∈ A, ∀ b : B, -pairRate a b.val u = c b * d w (P a)) ∧
    (∀ b j : B, pairRate b.val j.val u = Q w (P b.val) (P j.val) -
      c b * d w (P j.val) - c j * d w (P b.val))

end Graver.Recipients

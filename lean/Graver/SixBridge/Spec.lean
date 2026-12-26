import Graver.Recipients.Internal
import Graver.Recipients.Selection
noncomputable section
namespace Graver.SixBridge
open Spokes Complete Finset Module Bridge Generic Stack Recipients
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {G F : Family (Edge n)} {i v : Fin n} {A B : Finset (Fin n)}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

abbrev Space (n : ℕ) := J → FieldAt n

def Model (G : Family (Edge n)) (i v : Fin n) : Prop :=
  ∃ (Q : Space n →ₗ[FieldAt n] Form n)
    (M : (second G i v) → Space n →ₗ[FieldAt n] DualCol n),
    StackHyp (first G i v) (second G i v) (P v) Q M ∧
      ∀ (c : second G i v → FieldAt n) (d : Space n →ₗ[FieldAt n] DualCol n),
        (∀ b, M b = c b • d) →
          CrossModel (doubleDelete G i v) (first G i v) (second G i v) Q c d ∧
          InternalRates (doubleDelete G i v) (first G i v) (second G i v) Q c d

end Graver.SixBridge

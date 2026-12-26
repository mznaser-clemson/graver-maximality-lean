import Graver.FlatProof.Active
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000

def induced (G : Family (Graver.Edge n)) (T : Finset (Fin n)) := meet G (onSet T)

theorem count (G : Family (Graver.Edge n)) (T : Finset (Fin n)) :
    (∑ i ∈ T, valence G i) + size (induced G Tᶜ) = size G + size (induced G T) := by
  classical
  simp only [incidence,size,card_filter]
  rw [sum_comm]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have ne : e.val.1 ≠ e.val.2 := e.property.ne
  have pair (i : Fin n) :
      (if G e ∧ touches e i then 1 else 0 : ℕ) =
        (if G e ∧ e.val.1 = i then 1 else 0) + (if G e ∧ e.val.2 = i then 1 else 0) := by
    unfold touches
    split_ifs <;> grind
  simp_rw [pair,sum_add_distrib]
  by_cases ge : G e
  · by_cases a : e.val.1 ∈ T <;> by_cases b : e.val.2 ∈ T <;>
      simp [induced,meet,onSet,ge,a,b]
  simp [induced,meet,ge]

theorem inside_bound (free : cofactor n G = size G) (S : Finset (Fin n)) :
    size (induced G S) ≤ 3 * S.card - 6 + (if S.card = 2 then 1 else 0) := by
  have one := extend_size (cofactor n) (induced G S) (B:=G) (fun _ m => m.1)
  have two := (cofactor n).mono (show incl (induced G S) (onSet S) from fun _ m => m.2)
  rw [Complete.formula (cofactor_rules n)] at two
  omega

end Graver.Boundary

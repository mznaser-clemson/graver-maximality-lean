import Graver.Distribution.Local
import Graver.Comparison.FromFlat

/-! Main deduction with explicit remaining geometric statements. -/
namespace Graver.Distribution
open Spokes Complete Finset Bridge Sharing Comparison

def Opt {n : ℕ} (B : Family (Edge n)) : Prop :=
  Best (typeCount affineLows) (twinScore affineLows) B

def Single : Prop :=
  ∀ n, FirstFailure n → ∀ B : Family (Edge n), Opt B →
    ∀ M : Fin n → Finset (Fin n), (∀ i, Selected B i (M i)) → ∀ i, ∀ v ∈ M i, 7 ≤ valence B v

def Many : Prop :=
  ∀ n, FirstFailure n → ∀ B : Family (Edge n), Opt B →
    ∀ M : Fin n → Finset (Fin n), (∀ i, Selected B i (M i)) → ∀ v,
    2 ≤ (senders M v).card → (senders M v).card + 5 ≤ valence B v

def Mixed : Prop :=
  ∀ n, FirstFailure n → ∀ B : Family (Edge n), Opt B →
    ∀ M : Fin n → Finset (Fin n), (∀ i, Selected B i (M i)) → ∀ v,
    0 < (senders M v).card → 0 < (adjacentA B v).card →
    8 ≤ valence B v ∧ (valence B v = 8 → (senders M v).card + (adjacentA B v).card ≤ 5)

def Six : Prop :=
  ∀ n, FirstFailure n → ∀ B : Family (Edge n), Opt B → ∃ E, Recipients B E

theorem geometric_step (law : ∀ n, FlatFormula n) (one : Single) (many : Many)
    (mix : Mixed) (sixth : Six) : GeometricStep := by
  intro n h B best
  obtain ⟨M,s⟩ := select h best.1
  obtain ⟨E,r⟩ := sixth n h B best
  have piv : PivotBounds B M := ⟨one n h B best M s,many n h B best M s,mix n h B best M s⟩
  exact route h best.1 (exclusive (xandv_of_formula law) (law n).smaller h best) s piv r

theorem equality (law : ∀ n, FlatFormula n) (one : Single) (many : Many)
    (mix : Mixed) (sixth : Six) : RankEquality :=
  conditional_equality (weak_of_formula law) (geometric_step law one many mix sixth)

end Graver.Distribution

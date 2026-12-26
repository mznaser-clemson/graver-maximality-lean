import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Pi

/-! Section 9. One unit is 80 ticks. Each group contributes 10r ticks
at one of its external recipients. No rounding or natural subtraction. -/
namespace Graver.Charge
open Finset

variable {V : Type*} [Fintype V]

/-- A row expression for a nonzero block at x, with equilibrium at all
its surviving neighbors. This is the exceptional D = 9, m = 4 case.
Local independence is stated directly as injectivity at the zero vector. -/
structure Blocked (V : Type*) [Fintype V] (x : V) where
  H : SimpleGraph V
  [adj : DecidableRel H.Adj]
  dir : V → V → Fin 3 → ℝ
  c : V → V → ℝ
  symm : ∀ i j, c i j = c j i
  target : (∑ u ∈ H.neighborFinset x, c x u • dir x u) ≠ 0
  balance : ∀ u, H.Adj x u →
    (∑ v ∈ H.neighborFinset u, c u v • dir u v) = 0
  indep : ∀ u, H.Adj x u → ∀ a : V → ℝ,
    (∑ v ∈ H.neighborFinset u, a v • dir u v) = 0 →
    ∀ v, H.Adj u v → a v = 0

theorem impossible {x : V} (B : Blocked V x) : False := by
  letI := B.adj
  apply B.target
  apply sum_eq_zero
  intro u hu
  have h : B.H.Adj x u := (B.H.mem_neighborFinset x u).mp hu
  rw [B.symm, B.indep u h (B.c u) (B.balance u h) x h.symm, zero_smul]

def cost (r : List ℕ) : ℕ := (r.map (10 * ·)).sum

theorem external (r : List ℕ) (h : ∀ a ∈ r, a ≤ 4) :
    cost r ≤ 40 * r.length ∧ ((∃ a ∈ r, a ≤ 2) → cost r + 20 ≤ 40 * r.length) := by
  induction r with
  | nil => simp [cost]
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨h₁, h₂⟩ := ih h.2
    have ha := h.1
    rw [show cost (a :: l) = 10 * a + cost l from rfl, List.length_cons]
    refine ⟨by omega, ?_⟩
    rintro ⟨b, hb, hb'⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := h₂ ⟨b, hb, hb'⟩
      omega

/-- Geometric and incidence inputs. m and t count pivot and ordinary
payments. Each entry in groups uses two further edges. -/
structure Receipts (x : V) (D incoming : ℕ) where
  m : ℕ
  t : ℕ
  groups : List ℕ
  slots : m + t + 2 * groups.length ≤ D
  twins : ∀ a ∈ groups, a ≤ 4
  many : m ≤ D - 5
  seven : D = 7 → (m = 0 → t ≤ 4) ∧ (m ≠ 0 → t = 0)
  eight : D = 8 → m ≠ 0 → m + t ≤ 5
  threshold : D < 9 → groups = []
  saturated : D = 9 → m = 4 → m + t + 2 * groups.length = D →
    (∀ a ∈ groups, 3 ≤ a) → Blocked V x
  charge : incoming ≤ 40 * m + 20 * t + cost groups

theorem capacity {x : V} {D incoming : ℕ} (hd : 7 ≤ D) (R : Receipts x D incoming) :
    incoming + 480 ≤ 80 * D := by
  have h := R.charge
  have s := R.slots
  have m := R.many
  obtain ⟨c, save⟩ := external R.groups R.twins
  by_cases h7 : D = 7
  · obtain ⟨u,v⟩ := R.seven h7
    have := R.threshold (by omega)
    rw [this, show cost [] = 0 from rfl] at h
    by_cases hm : R.m = 0
    · specialize u hm
      omega
    · specialize v hm
      omega
  by_cases h8 : D = 8
  · rw [R.threshold (by omega), show cost [] = 0 from rfl] at h
    by_cases hm : R.m = 0
    · omega
    · have := R.eight h8 hm
      omega
  by_cases hd9 : D = 9 ∧ R.m = 4 ∧ R.m + R.t + 2 * R.groups.length = D
  · by_cases cheap : ∃ a ∈ R.groups, a ≤ 2
    · specialize save cheap
      omega
    · exact (impossible (R.saturated hd9.1 hd9.2.1 hd9.2.2
        (fun a ha => Nat.lt_of_not_ge (fun he => cheap ⟨a,ha,he⟩)))).elim
  · omega

/-- Handshaking and conservation eliminate the candidate basis once
the payment rule and the local structural inputs have been established. -/
theorem no_distribution (G : SimpleGraph V) [DecidableRel G.Adj]
    (basis : G.edgeFinset.card + 6 = 3 * Fintype.card V)
    (minimum : ∀ x, 5 ≤ G.degree x)
    (pay : V → V → ℕ)
    (sent : ∀ x, ∑ y, pay x y = if G.degree x = 5 then 80 else 0)
    (low : ∀ x, G.degree x ≤ 6 → ∑ y, pay y x = 0)
    (high : ∀ x, 7 ≤ G.degree x → Receipts x (G.degree x) (∑ y, pay y x)) : False := by
  have localBound (x : V) : (∑ y, pay y x) + 480 ≤ (∑ y, pay x y) + 80 * G.degree x := by
    rw [sent]
    have := minimum x
    by_cases h : G.degree x ≤ 6
    · rw [low x h]
      split <;> omega
    · have hd : 7 ≤ G.degree x := by omega
      have := capacity hd (high x hd)
      omega
  have total := sum_le_sum (s := univ) (fun x _ => localBound x)
  rw [sum_add_distrib, sum_add_distrib, sum_comm, ← mul_sum,
      G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at total
  omega

end Graver.Charge


import Graver.Complete
import Graver.Spokes.Isolated

/-! The allocation rule in Section 9, including the optimization used
in Section 3. All cardinalities refer to the original basis. -/
namespace Graver
open Spokes Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Entry sets for halves, quarters, fifths, and external eighths. -/
structure Routes (n : ℕ) where
  half : Fin n → Finset (Fin n)
  quarter : Fin n → Finset (Fin n)
  fifth : Fin n → Finset (Fin n)
  eighth : Fin n → Finset (Fin n)

namespace Routes
variable (p : Routes n)

def payments (i v : Fin n) : ℕ :=
  (if v ∈ p.half i then 40 else 0) + (if v ∈ p.quarter i then 20 else 0) +
  (if v ∈ p.fifth i then 16 else 0) + (if v ∈ p.eighth i then 10 else 0)

def Shape (i : Fin n) (a b c d : ℕ) : Prop :=
  (p.half i).card = a ∧ (p.quarter i).card = b ∧
  (p.fifth i).card = c ∧ (p.eighth i).card = d

def sends (B : Family (Edge n)) (i : Fin n) : Prop :=
  if valence B i = 5 then p.Shape i 2 0 0 0 ∨ p.Shape i 0 0 5 0 ∨
    p.Shape i 0 4 0 0 ∨ p.Shape i 0 3 0 2 else p.Shape i 0 0 0 0

theorem row_sum (B : Family (Edge n)) (i : Fin n) (h : p.sends B i) :
    ∑ v, p.payments i v = if valence B i = 5 then 80 else 0 := by
  have cost (s : Finset (Fin n)) (k : ℕ) :
      (∑ v, if v ∈ s then k else 0) = s.card * k := by
    rw [← sum_filter]
    simp
  simp only [payments, sum_add_distrib, cost]
  unfold sends Shape at h
  split at h <;> rename_i he
  · rw [if_pos he]
    rcases h with h|h|h|h <;> omega
  · rw [if_neg he]
    omega

def number (f : Fin n → Finset (Fin n)) (v : Fin n) :=
  (univ.filter (fun i => v ∈ f i)).card

def ordinary (v : Fin n) := number p.quarter v + number p.fifth v

theorem column_sum (v : Fin n) :
    ∑ i, p.payments i v = number p.half v * 40 + number p.quarter v * 20 +
      number p.fifth v * 16 + number p.eighth v * 10 := by
  have cost (s : Fin n → Finset (Fin n)) (k : ℕ) :
      (∑ i, if v ∈ s i then k else 0) = number s v * k := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    rfl
  simp only [payments, sum_add_distrib, cost]

/-- Local geometric data prior to assigning numerical costs. Each entry
in groups is the multiplicity of a fixed twin group's external pair. -/
structure Local (v : Fin n) (D : ℕ) where
  groups : List ℕ
  grouped : groups.sum = number p.eighth v
  disjoint : number p.half v + p.ordinary v + 2 * groups.length ≤ D
  small : ∀ a ∈ groups, a ≤ 4
  mover : 2 ≤ number p.half v → number p.half v + 5 ≤ D
  single : D = 7 → number p.half v = 0 → p.ordinary v ≤ 4
  mixed : 0 < number p.half v → 0 < p.ordinary v →
    8 ≤ D ∧ (D = 8 → number p.half v + p.ordinary v ≤ 5)
  external : groups ≠ [] → 9 ≤ D
  blocked : D = 9 → number p.half v = 4 →
    number p.half v + p.ordinary v + 2 * groups.length = D →
    (∀ a ∈ groups, 3 ≤ a) → Charge.Blocked (Fin n) v

theorem group_cost (l : List ℕ) : Charge.cost l = 10 * l.sum := by
  induction l with
  | nil => rfl
  | cons a s ih => simp [Charge.cost] at *; rw [ih, Nat.mul_add]

def receipts {v : Fin n} {D : ℕ} (hd : 7 ≤ D) (h : p.Local v D) :
    Charge.Receipts v D (∑ i, p.payments i v) where
  m := number p.half v
  t := p.ordinary v
  groups := h.groups
  slots := h.disjoint
  twins := h.small
  many := by have := h.mover; omega
  seven := by
    intro h7
    refine ⟨h.single h7, ?_⟩
    intro pos
    by_contra! nz
    have := (h.mixed (by omega) (by omega)).1
    omega
  eight := by
    intro h8 pos
    by_cases he : p.ordinary v = 0
    · have := h.mover
      omega
    · exact (h.mixed (by omega) (by omega)).2 h8
  threshold := by
    intro lt
    by_contra ne
    exact Nat.not_le_of_gt lt (h.external ne)
  saturated := h.blocked
  charge := by
    rw [p.column_sum,group_cost,h.grouped]
    unfold ordinary
    omega
end Routes

structure Routing (B : Family (Edge n)) where
  p : Routes n
  shapes : ∀ i, p.sends B i
  none : ∀ v, valence B v ≤ 6 → ∀ i,
    v ∉ p.half i ∧ v ∉ p.quarter i ∧ v ∉ p.fifth i ∧ v ∉ p.eighth i
  inputs : ∀ v, 7 ≤ valence B v → p.Local v (valence B v)

def Routing.allocation {B : Family (Edge n)} (r : Routing B) : Allocation B where
  pay := r.p.payments
  sent := fun i => r.p.row_sum B i (r.shapes i)
  low := by
    intro v h
    apply sum_eq_zero
    intro i _
    obtain ⟨h1,h2,h3,h4⟩ := r.none v h i
    simp [Routes.payments,h1,h2,h3,h4]
  high := fun v h => r.p.receipts h (r.inputs v h)

/-- Count type A labels, then count ordered pairs of type A labels
with equal neighbor sets. A group of size r contributes r squared. -/
def typeCount (A : Family (Edge n) → Finset (Fin n)) (B : Family (Edge n)) := (A B).card
def twinScore (A : Family (Edge n) → Finset (Fin n)) (B : Family (Edge n)) :=
  ∑ v ∈ A B, ((A B).filter (fun u =>
    (graphOf B).neighborSet u = (graphOf B).neighborSet v)).card

theorem from_geometry
    (weak : ∀ n E, spatial n E ≤ cofactor n E)
    (sr : ∀ n, LowRules (spatial n) touches (listing n))
    (cr : ∀ n, LowRules (cofactor n) touches (listing n))
    (A : ∀ n, Family (Edge n) → Finset (Fin n))
    (route : ∀ n, FirstFailure n → ∀ B : Family (Edge n),
      Best (typeCount (A n)) (twinScore (A n)) B → Nonempty (Routing B)) : RankEquality := by
  refine reduction weak (fun m => Complete.full (cr m)) ?_ (fun n => typeCount (A n)) (fun n => twinScore (A n)) ?_
  · intro m fail
    exact fail.lowAgreement (sr m) (cr m)
  · intro m fail B best
    exact (route m fail B best).map Routing.allocation
end
end Graver


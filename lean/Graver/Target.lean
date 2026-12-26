import Graver.Spokes.Five
import Graver.Charge
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The rank comparison of Theorem 2.1, expressed over rational
function fields. No fresh indeterminates are needed for the second
matrix: the two spans are taken separately. -/
noncomputable section
namespace Graver
open Spokes Module Submodule

section Rows
variable {K E W : Type} [Field K] [AddCommGroup W] [Module K W]
    (f : E → W)
def rows (K : Type) [Field K] [Module K W] (f : E → W) (A : Family E) :=
  Submodule.span K (f '' {x | A x})

theorem rows_mono {A B : Family E} (h : incl A B) : rows K f A ≤ rows K f B :=
  Submodule.span_mono (Set.image_mono (fun _ he => h _ he))

def rowRank (K : Type) [Field K] [Module K W] [FiniteDimensional K W]
    (f : E → W) : Spokes.Rank E where
  val A := finrank K (rows K f A)
  zero := by simp [rows, nullSet]
  mono := fun h => Submodule.finrank_mono (rows_mono f h)
  unit := by
    classical
    intro A e
    have hs : rows K f (add A e) = rows K f A ⊔ Submodule.span K {f e} := by
      unfold rows
      rw [show {x | add A e x} = {x | A x} ∪ {e} by rfl, Set.image_union,
        Set.image_singleton, Submodule.span_union]
    rw [hs]
    have one : finrank K (Submodule.span K {f e}) ≤ 1 := by
      simpa using (finrank_span_le_card (R := K) ({f e} : Set W))
    have := Submodule.finrank_sup_add_finrank_inf_eq (rows K f A) (Submodule.span K {f e})
    omega
  submod := by
    intro A B
    have hu : rows K f (join A B) = rows K f A ⊔ rows K f B := by
      unfold rows
      rw [show {x | join A B x} = {x | A x} ∪ {x | B x} by rfl, Set.image_union,
          Submodule.span_union]
    have hi : rows K f (meet A B) ≤ rows K f A ⊓ rows K f B :=
      le_inf (rows_mono f fun _ h => h.1) (rows_mono f fun _ h => h.2)
    rw [hu, ← Submodule.finrank_sup_add_finrank_inf_eq (rows K f A) (rows K f B)]
    exact Nat.add_le_add_left (Submodule.finrank_mono hi) _
end Rows

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Slot (n : ℕ) := Fin n × Fin 3
abbrev Poly (n : ℕ) := MvPolynomial (Slot n) ℚ
abbrev FieldAt (n : ℕ) := FractionRing (Poly n)

variable {n : ℕ}
def pos (a : Fin n) (i : Fin 3) : FieldAt n :=
  algebraMap (Poly n) (FieldAt n) (MvPolynomial.X (a,i))

def diff (e : Edge n) (i : Fin 3) := pos e.val.1 i - pos e.val.2 i

def bar (e : Edge n) (v : Fin 3 → FieldAt n) (j : Slot n) : FieldAt n :=
  if j.1 = e.val.1 then v j.2 else if j.1 = e.val.2 then -(v j.2) else 0

def spatial (n : ℕ) : Spokes.Rank (Edge n) :=
  rowRank (FieldAt n) (fun e : Edge n => bar e (diff e))

def cofactor (n : ℕ) : Spokes.Rank (Edge n) :=
  rowRank (FieldAt n) (fun e : Edge n => bar e (fun k =>
    if k = 0 then diff e 0 ^ 2 else if k = 1 then diff e 0 * diff e 1 else diff e 1 ^ 2))

/-- Open goal. -/
def RankEquality : Prop := ∀ n (E : Family (Edge n)), spatial n E = cofactor n E

def FirstFailure (n : ℕ) : Prop :=
  (∃ E, spatial n E ≠ cofactor n E) ∧
    ∀ m < n, ∀ E, spatial m E = cofactor m E

theorem least_order (h : ¬ RankEquality) : ∃ n, FirstFailure n := by
  classical
  unfold RankEquality at h
  push_neg at h
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro m hm E
  by_contra hne
  exact Nat.find_min h hm ⟨E,hne⟩

theorem nontrivial_order (h : FirstFailure n) : 2 ≤ n := by
  obtain ⟨E, hE⟩ := h.1
  by_contra! hsmall
  have hnone : E = nullSet := by
    funext e
    have lt := e.property
    have ub := e.val.2.isLt
    omega
  rw [hnone, (spatial n).zero, (cofactor n).zero] at hE
  contradiction

/-- These are the exact inputs to the Section 9 contradiction. -/
structure Distribution (n : ℕ) where
  G : SimpleGraph (Fin n)
  [adj : DecidableRel G.Adj]
  basis : G.edgeFinset.card + 6 = 3 * n
  minimum : ∀ x, 5 ≤ G.degree x
  pay : Fin n → Fin n → ℕ
  sent : ∀ x, ∑ y, pay x y = if G.degree x = 5 then 80 else 0
  low : ∀ x, G.degree x ≤ 6 → ∑ y, pay y x = 0
  high : ∀ x, 7 ≤ G.degree x → Charge.Receipts x (G.degree x) (∑ y, pay y x)

/-- Conditional reduction. The construction argument is still required. -/
theorem of_distribution (construct : ∀ m, 2 ≤ m → FirstFailure m →
    Nonempty (Distribution m)) : RankEquality := by
  by_contra h
  obtain ⟨m, hm⟩ := least_order h
  obtain ⟨D⟩ := construct m (nontrivial_order hm) hm
  letI := D.adj
  exact Charge.no_distribution D.G (by simpa using D.basis) D.minimum D.pay D.sent D.low D.high

end Graver


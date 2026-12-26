import Graver.Comparison.X

/-! Extra constraints supported away from the apex. -/
noncomputable section
namespace Graver.CofactorFan
open Spokes Complete Finset Comparison Midpoint Zero One Submodule
open scoped Classical
variable {n : ℕ} {v : Fin n}

structure Extra (v : Fin n) where
  poly : Graver.Edge n → Slot n → Poly n
  off : ∀ e i, poly e (v,i) = 0
  fixed : ∀ (q : Crossing.V (FieldAt n)) e s,
    MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n)) (Crossing.draw v q) (poly e s) =
      algebraMap (Poly n) (FieldAt n) (poly e s)

namespace Extra

def empty (v : Fin n) : Extra v := ⟨fun _ _ => 0,fun _ _ => rfl,by simp⟩

variable (A : Extra v)

def vec (e : Graver.Edge n) (s : Slot n) : FieldAt n :=
  algebraMap (Poly n) (FieldAt n) (A.poly e s)

def space := Submodule.span (FieldAt n) (Set.range A.vec)

def system (G : Family (Graver.Edge n)) := A.space ⊔ rows (FieldAt n) (row true) G

def rank (G : Family (Graver.Edge n)) := Module.finrank (FieldAt n) (A.system G)

def spans (G : Family (Graver.Edge n)) (e : Graver.Edge n) := row true e ∈ A.system G

def two (G : Family (Graver.Edge n)) (e f : Graver.Edge n) :=
  A.rank (add (add G e) f) = A.rank G + 2

end Extra
end Graver.CofactorFan

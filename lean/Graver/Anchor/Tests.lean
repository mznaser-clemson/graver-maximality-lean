import Graver.Anchor.Own
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated
open scoped Classical
variable {n : ℕ} {k l z : Fin n} {s : FieldAt n}

abbrev Row (n : ℕ) := Loads n →ₗ[FieldAt n] FieldAt n

def leg (z k : Fin n) : Row n where
  toFun w := rel z k ⬝ᵥ vel w k
  map_add' a b := by
    change rel z k ⬝ᵥ (vel a k + vel b k) = _
    rw [dotProduct_add]
  map_smul' a b := by
    change rel z k ⬝ᵥ (a • vel b k) = _
    rw [dotProduct_smul]; rfl

def lengthRate (k z : Fin n) : Row n := -(leg z k + leg k z)

theorem lengthRate_apply (k z : Fin n) (w : Loads n) :
    lengthRate k z w = test w k z := by
  change -(rel z k ⬝ᵥ vel w k + rel k z ⬝ᵥ vel w z) = _
  rw [test,show rel z k = -rel k z from (neg_sub _ _).symm,neg_dotProduct,dotProduct_sub]
  abel

def gap (k l z : Fin n) (s : FieldAt n) := lengthRate k z - s • lengthRate l z
def omegaRow (k l z : Fin n) (s : FieldAt n) := leg z k - s • leg z l

theorem gap_eq {w : Loads n} :
    gap k l z s w = 0 ↔ test w k z = s * test w l z := by
  rw [gap,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    lengthRate_apply,lengthRate_apply,sub_eq_zero]

theorem pin_eq {w : Loads n} (hw : vel w z = 0) :
    gap k l z s w = - omegaRow k l z s w := by
  have zero (a : Fin n) : leg a z w = 0 := by
    change rel a z ⬝ᵥ vel w z = 0
    rw [hw,dotProduct_zero]
  simp only [gap,omegaRow,lengthRate,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.neg_apply,LinearMap.add_apply,zero]
  ring

def Kills (V : Submodule (FieldAt n) (Loads n)) (r : Row n) := ∀ u ∈ V, r u = 0

section Linear
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    {V : Submodule K E} {a b c : E →ₗ[K] K} {u : E}

theorem cut (m : u ∈ V) (na : a u ≠ 0) (bu : b u = 0)
    (h : ∀ z ∈ V, a z = 0 → b z = 0) (z : E) (hz : z ∈ V) : b z = 0 := by
  have eq := h (z - (a z / a u) • u) (V.sub_mem hz (V.smul_mem _ m))
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ na,sub_self])
  simpa only [map_sub,map_smul,bu,smul_zero,sub_zero] using eq

theorem turn_test (m : u ∈ V) (nc : c u ≠ 0)
    (h : ∀ z ∈ V, a z = 0 → c z = 0) (z : E) (hz : z ∈ V) (cz : c z = 0) :
    a z = 0 := by
  have na : a u ≠ 0 := fun e => nc (h u m e)
  have eq := h (z - (a z / a u) • u) (V.sub_mem hz (V.smul_mem _ m))
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ na,sub_self])
  rw [map_sub,map_smul,smul_eq_mul,cz,zero_sub,neg_eq_zero] at eq
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_right nc)).resolve_right na

end Linear

end Graver.Anchor

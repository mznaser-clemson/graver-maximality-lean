import Graver.Recipients.Projection

/-! The independent symmetric tests determine a unique form for every
covector. The resulting family is linear in the covector. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

open Isolated Spatial
variable {n : ℕ} {U : Finset (Fin n)} {e f : Edge n}

def mixed (c : Fin n → FieldAt n) (D : DualCol n) (i j : Fin n) :=
  c i * D (P j) + c j * D (P i)

def values (U : Finset (Fin n)) (e f : Edge n) (c : Fin n → FieldAt n) :
    DualCol n →ₗ[FieldAt n] TestRange U where
  toFun D := (fun i => mixed c D i.val i.val, mixed c D e.val.1 e.val.2,
    mixed c D f.val.1 f.val.2,0)
  map_add' := by intro D D'; ext <;> simp [mixed] <;> ring
  map_smul' := by intro t D; ext <;> simp [mixed] <;> ring

theorem interpolate_ten (eight : U.card = 8) (he : onSet U e) (hf : onSet U f) (ne : e ≠ f)
    (E : Basis J (FieldAt n) (Col n)) (c : Fin n → FieldAt n) :
    ∃ H : DualCol n →ₗ[FieldAt n] Form n, ∀ D,
      (∀ x y, H D x y = H D y x) ∧
      (∀ i ∈ U, H D (P i) (P i) = mixed c D i i) ∧
      H D (P e.val.1) (P e.val.2) = mixed c D e.val.1 e.val.2 ∧
      H D (P f.val.1) (P f.val.2) = mixed c D f.val.1 f.val.2 := by
  let iso := LinearEquiv.ofBijective _ (test_bijective eight he hf ne E)
  let H := iso.symm.toLinearMap.comp (values U e f c)
  refine ⟨H,fun D => ?_⟩
  have act : test U e f E (H D) = values U e f c D := iso.apply_symm_apply _
  refine ⟨sym_of_tests (U:=U) (e:=e) (f:=f) E (H D)
    (congrArg (fun x => x.2.2.2) act),?_,?_,?_⟩
  · exact fun i hi => congrFun (congrArg Prod.fst act) ⟨i,hi⟩
  · exact congrArg (fun x => x.2.1) act
  exact congrArg (fun x => x.2.2.1) act

def transposeH (H : DualCol n →ₗ[FieldAt n] Form n) :
    Col n →ₗ[FieldAt n] Col n →ₗ[FieldAt n] Rate (FieldAt n) (DualCol n) where
  toFun x := (H.flip x).flip
  map_add' := by intro x y; ext z D; simp
  map_smul' := by intro t x; ext z D; simp

def evaluateD (n : ℕ) : Col n →ₗ[FieldAt n] Rate (FieldAt n) (DualCol n) :=
  (LinearMap.id : DualCol n →ₗ[FieldAt n] DualCol n).flip

theorem unique_ten (eight : U.card = 8) (he : onSet U e) (hf : onSet U f) (ne : e ≠ f)
    (q r : Form n) (sym : ∀ x y, q x y = q y x) (sym' : ∀ x y, r x y = r y x)
    (diag : ∀ i ∈ U, q (P i) (P i) = r (P i) (P i))
    (qe : q (P e.val.1) (P e.val.2) = r (P e.val.1) (P e.val.2))
    (qf : q (P f.val.1) (P f.val.2) = r (P f.val.1) (P f.val.2)) : q = r := by
  apply sub_eq_zero.mp
  apply two_pairs eight he hf ne (q-r)
  · intro x y
    simp only [LinearMap.sub_apply,sym x y,sym' x y]
  · intro i hi
    exact sub_eq_zero.mpr (diag _ hi)
  · exact sub_eq_zero.mpr qe
  exact sub_eq_zero.mpr qf

end Graver.Recipients

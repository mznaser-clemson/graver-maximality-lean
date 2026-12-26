import Graver.Bridge.AllMotions

/-! Lift any change of representative with zero pair rates to a single
velocity that is trivial on the full graph, including the deleted vertex. -/
noncomputable section
namespace Graver.Bridge
open Spokes Complete Spatial Spatial.Frame Generic Submodule
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

section
variable {I K V : Type} [Fintype I] [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] (p : Frame I K V)

theorem skew_extend (h : I → V) (skew : ∀ i j, p.P i (h j) = -p.P j (h i)) :
    ∃ f : Rate K V → V, (∀ i, f (p.P i) = h i) ∧
      (∀ C D : Rate K V, C (f D) + D (f C) = 0) ∧ ∀ C : Rate K V, C (f C) = 0 := by
  classical
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [p.size]; decide)
  obtain ⟨b,hb⟩ := p.gen k
  let f := b.constr K (fun i => h i.val)
  have basis (i : {i : I // i ≠ k}) : f (b i) = h i.val :=
    b.constr_basis K (fun i => h i.val) i
  have row (i : I) (C : Rate K V) : p.P i (f C) = -C (h i) := by
    rw [← b.sum_repr C,map_sum,map_sum]
    simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,basis]
    simp_rw [skew i, ← hb, smul_neg,Finset.sum_neg_distrib]
  have eval (i : I) : f (p.P i) = h i := by
    apply sub_eq_zero.mp
    apply p.separates k
    intro j _
    rw [map_sub,row,skew i,neg_neg,sub_self]
  have alt (C D : Rate K V) : C (f D) + D (f C) = 0 := by
    rw [← b.sum_repr C]
    simp only [LinearMap.sum_apply,map_sum,map_smul,LinearMap.smul_apply,basis]
    simp_rw [hb,row,smul_neg,Finset.sum_neg_distrib,neg_add_cancel]
  refine ⟨f,eval,alt,?_⟩
  intro C
  linear_combination alt C C / 2
end

def asVelocity (z : Fin n → Aug n) : Velocity n where
  toFun x := ∑ j : Slot n, x j * z j.1 (some j.2)
  map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum,mul_assoc]

theorem augmented (z : Fin n → Aug n) (diag : ∀ a, P a (z a) = 0) (a : Fin n) :
    augment a (asVelocity z) = z a := by
  have eq (i) : component (asVelocity z) a i = z a (some i) := by
    simp [component,asVelocity,Pi.single_apply]
  funext k
  cases k with
  | none =>
    have := diag a
    rw [P_apply] at this
    change -(∑ i, pos a i * component (asVelocity z) a i) = _
    simp_rw [eq]
    exact (eq_neg_of_add_eq_zero_left this).symm
  | some i => exact eq i

theorem global_shift (p : Frame (Label B v) (FieldAt n) (Aug n))
    (hp : ∀ i, p.P i = P i.val) (d : Label B v → Aug n)
    (hd : ∀ i j, p.P i (d j) = -p.P j (d i)) :
    ∃ u : Velocity n, u ∈ velocities (allEdges (Edge n)) ∧
      ∀ i : Label B v, augment i.val u = d i := by
  obtain ⟨f,hf,alt,diag⟩ := skew_extend p d hd
  let z := fun a : Fin n => f (P a)
  have eq := augmented z (fun a => diag (P a))
  refine ⟨asVelocity z,?_,fun i => (eq i.val).trans (by unfold z; rw [← hp,hf])⟩
  have h : bars (allEdges (Edge n)) ≤ LinearMap.ker (asVelocity z) := by
    apply span_le.mpr
    rintro _ ⟨e,_,rfl⟩
    change asVelocity z (loadRow e) = 0
    have r := mixed e.val.1 e.val.2 (asVelocity z)
    rw [eq,eq,pair_value] at r
    have s := alt (P e.val.1) (P e.val.2)
    rw [P_apply,P_apply] at s
    exact neg_eq_zero.mp (r.symm.trans s)
  exact (mem_dualAnnihilator _).mpr (fun _ m => h m)
end Graver.Bridge


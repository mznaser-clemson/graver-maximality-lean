import Graver.Twin.Defect

/-! Interpolation at i after deleting a different type A low.
Descending a velocity by an arbitrary old-field functional preserves the
twice-deleted equations and the scalar test at j. The scalar test at i
then vanishes with coefficients over the field omitting i. -/

noncomputable section
namespace Graver.Twin
open Spokes Complete Generic Bridge Spatial Stack Module Submodule Finset Isolated
open scoped Classical

section Separate
variable {S K : Type} [Field S] [Field K] [Algebra S K]
open MvPolynomial

private theorem affine_zero {x : Fin 3 → K} (fresh : AlgebraicIndependent S x)
    (a : Axis → S) (h : algebraMap S K (a none) +
      ∑ k, x k * algebraMap S K (a (some k)) = 0) : ∀ k, a k = 0 := by
  let f : MvPolynomial (Fin 3) S := C (a none) + ∑ k, X k * C (a (some k))
  have zero := fresh.eq_zero_of_aeval_eq_zero f (by simpa [f] using h)
  have evals (y : Fin 3 → S) : a none + ∑ k, y k * a (some k) = 0 := by
    simpa [f] using congrArg (eval y) zero
  have c : a none = 0 := by simpa using evals 0
  intro k
  cases k with
  | none => exact c
  | some k => simpa [c,Pi.single_apply] using evals (Pi.single k 1)

end Separate

variable {n : ℕ} {G : Family (Edge (n+1))} {i j : Fin (n+1)}

private def compress (f : FieldAt n → FieldAt n) (u : Velocity n) : Velocity n :=
  (Pi.basisFun (FieldAt n) (Slot n)).constr (FieldAt n)
    (fun s => f (u (Pi.single s 1)))

private theorem compress_component (f : FieldAt n → FieldAt n) (u : Velocity n)
    (a : Fin n) (k : Fin 3) : component (compress f u) a k = f (component u a k) := by
  simpa [compress,component] using (Pi.basisFun (FieldAt n) (Slot n)).constr_basis (FieldAt n)
    (fun s => f (u (Pi.single s 1))) (a,k)

/-- Additive compression on the large field that is linear in old scalars. -/
private def OldLinear (i : Fin (n+1)) (f : FieldAt (n+1) →+ FieldAt (n+1)) : Prop :=
  ∀ a b, f (renameField i a * b) = renameField i a * f b

private theorem pos_old {f : FieldAt (n+1) →+ FieldAt (n+1)} (lin : OldLinear i f)
    {a : Fin (n+1)} (ha : a ≠ i) (k : Fin 3) (b : FieldAt (n+1)) :
    f (pos a k * b) = pos a k * f b := by
  obtain ⟨c,rfl⟩ := Fin.exists_succAbove_eq ha
  rw [← rename_pos,lin]

private theorem compress_rate {f : FieldAt (n+1) →+ FieldAt (n+1)} (lin : OldLinear i f)
    (u : Velocity (n+1)) {a b : Fin (n+1)} (ha : a ≠ i) (hb : b ≠ i) :
    pairRate a b (compress f u) = f (pairRate a b u) := by
  simp only [pairRate,compress_component,map_sum,sub_mul,map_sub,pos_old lin ha,pos_old lin hb]

private theorem compress_defect {f : FieldAt (n+1) →+ FieldAt (n+1)} (lin : OldLinear i f)
    (u : Velocity (n+1)) {a : Fin (n+1)} (off : i ∉ neighbors G a)
    (p : Five G a) (d : Label G a → FieldAt n) (hd : ∀ k, renameField i (d k) = p.δ k)
    (t : Axis) : defect p (compress f u) t = f (defect p u t) := by
  simp only [defect,LinearMap.sum_apply,sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    smul_eq_mul,map_sum]
  apply sum_congr rfl
  intro k _
  have ne : k.val ≠ i := fun h => off (h ▸ k.property)
  rw [← hd,lin]
  cases t <;> simp [augment,compress_component,map_sum,pos_old lin ne]

private theorem compress_test {f : FieldAt (n+1) →+ FieldAt (n+1)} (lin : OldLinear i f)
    (u : Velocity (n+1)) (ji : j ≠ i) (off : i ∉ neighbors G j)
    (p : Five G j) (d : Label G j → FieldAt n) (hd : ∀ k, renameField i (d k) = p.δ k) :
    test p (compress f u) = f (test p u) := by
  simp only [test,LinearMap.comp_apply,P_apply,compress_defect lin u off p d hd,
    map_add,map_sum,pos_old lin ji]

private theorem compress_rest {f : FieldAt (n+1) →+ FieldAt (n+1)} (lin : OldLinear i f)
    (u : Velocity (n+1)) (hu : u ∈ velocities (without G j)) :
    compress f u ∈ velocities (doubleDelete G i j) := by
  apply (vel_iff _ _).mpr
  intro e he
  have ha : e.val.1 ≠ i := fun h => he.1.2 (.inl h)
  have hb : e.val.2 ≠ i := fun h => he.1.2 (.inr h)
  rw [← pair_value,compress_rate lin u ha hb,pair_value,killEdge hu ⟨he.1.1,he.2⟩,map_zero]

set_option maxHeartbeats 850000 in
private theorem twin_succ (h : FirstFailure (n+1)) (w : Witness G) (ij : i ≠ j)
    (li : valence G i = 5) (lj : valence G j = 5)
    (ai : ¬ HasPivot G i) (aj : ¬ HasPivot G j)
    (u : Velocity (n+1)) (hu : u ∈ velocities (without G j)) : Fits G i u := by
  have off := not_neighbor h w lj li aj
  obtain ⟨p,_,d,hp,_,hd⟩ := Generic.data li
  obtain ⟨q,_,e,hq,_,he⟩ := Generic.frame i
    (show Fintype.card (Label G j) = 5 by simp [Label,card_neighbors,lj])
    (fun a : Label G j => a.val) Subtype.val_injective
    (fun a ha => off (ha ▸ a.property))
  rw [fit_iff p hp]
  letI := (renameField i).toAlgebra
  funext k
  apply (Module.forall_dual_apply_eq_zero_iff (FieldAt n) _).mp
  intro φ
  let f : FieldAt (n+1) →+ FieldAt (n+1) :=
    (renameField i).toAddMonoidHom.comp φ.toAddMonoidHom
  have lin : OldLinear i f := by
    intro a b
    change renameField i (φ (a • b)) = renameField i a * renameField i (φ b)
    rw [map_smul,smul_eq_mul,map_mul]
  have eqj : test q (compress f u) = 0 := by
    rw [compress_test lin u ij.symm off q e he,delete_zero q hq h w lj aj hu,map_zero]
  have eqi := common_test h w ij.symm lj li aj ai q hq p hp _ (compress_rest lin u hu) eqj
  rw [test,LinearMap.comp_apply,P_apply] at eqi
  simp only [compress_defect lin u off_neighbors p d hd] at eqi
  exact affine_zero (Generic.independent i) (fun t => φ (defect p u t)) eqi k

/-- All motions of the graph with j deleted interpolate at the five
neighbors of any other type A low i. No extremality hypothesis is used. -/
theorem twin_interpolation {m : ℕ} {B : Family (Edge m)} {a b : Fin m}
    (h : FirstFailure m) (w : Witness B) (ab : a ≠ b)
    (la : valence B a = 5) (lb : valence B b = 5)
    (aa : ¬ HasPivot B a) (ba : ¬ HasPivot B b)
    (u : Velocity m) (hu : u ∈ velocities (without B b)) :
    ∃ T : Rate (FieldAt m) (Aug m) →ₗ[FieldAt m] Aug m,
      ∀ k : Label B a, T (P k.val) = augment k.val u := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m => exact twin_succ h w ab la lb aa ba u hu

end Graver.Twin

import Graver.Recipients.OneBody

/-! A generic vertex cannot make a nonzero old-field list of rates
against an old rigid tetrahedron. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

open Spatial Isolated

section Fresh
open MvPolynomial
variable {S K Z : Type} [Field S] [Field K] [Algebra S K] [AddCommGroup Z] [Module K Z]

theorem fresh_linear (E : Basis J K Z) (x : Fin 3 → K) (fresh : AlgebraicIndependent S x)
    (q : Dual K Z) (old : ∀ i, q (E i) ∈ Set.range (algebraMap S K))
    (zero : q (lift E (bary x)) = 0) : q = 0 := by
  choose r hr using old
  let f : MvPolynomial (Fin 3) S :=
    C (r 0) + ∑ i, X i * C (r i.succ - r 0)
  have van : aeval x f = 0 := by
    simp only [lift,map_sum,map_smul,smul_eq_mul] at zero
    rw [Fin.sum_univ_succ] at zero
    simp only [bary,Fin.cons_zero,Fin.cons_succ] at zero
    simp only [f,map_add,aeval_C,map_sum,map_mul,aeval_X,map_sub,hr,mul_sub,
      Finset.sum_sub_distrib,← Finset.sum_mul]
    linear_combination zero
  have z := fresh.eq_zero_of_aeval_eq_zero f van
  have all (y : Fin 3 → S) : r 0 + ∑ i, y i * (r i.succ - r 0) = 0 := by
    simpa [f] using congrArg (eval y) z
  have a : r 0 = 0 := by simpa using all 0
  apply E.ext
  intro j
  rw [← hr]
  cases j using Fin.cases with
  | zero => simp [a]
  | succ j =>
    have b : r j.succ = 0 := by simpa [a,Pi.single_apply] using all (Pi.single j 1)
    simp [b]

end Fresh

variable {n : ℕ}

theorem old_linear {U : Finset (Fin (n+1))} {a : Fin (n+1)} (four : U.card = 4)
    (off : a ∉ U) (L : DualCol (n+1))
    (old : ∀ i ∈ U, L (P i) ∈ Set.range (renameField a))
    (z : L (P a) = 0) : L = 0 := by
  letI := (renameField a).toAlgebra
  obtain ⟨E,hE⟩ := tetra_basis (n+1)
  let g := U.orderIsoOfFin four
  let u : J → Fin (n+1) := fun i => (g i).val
  have inj : Function.Injective u := fun _ _ eq => g.injective (Subtype.ext eq)
  obtain ⟨A,hA⟩ := fourBasis (show Fintype.card J = 4 by decide) u inj
  have ne (i) : u i ≠ a := fun eq => off (eq ▸ (show u i ∈ U from (g i).property))
  choose s hs using fun i => Fin.exists_succAbove_eq (ne i)
  let r (i : J) := bary (pos (s i))
  have rep (i : J) : A i = lift E (renameField a ∘ r i) := by
    have eq : renameField a ∘ r i = bary (pos (u i)) := by
      funext j
      cases j using Fin.cases <;> simp [r,bary,rename_pos,hs]
    rw [eq,hA,hE]
  obtain ⟨t,ht⟩ := rebase (renameField a) E A r rep
  apply fresh_linear (S:=FieldAt n) E _ (Generic.independent a) L _ (by rwa [← hE])
  choose b hb using fun i => old (u i) (g i).property
  intro j
  refine ⟨∑ i, t j i * b i,?_⟩
  rw [ht]
  change renameField a _ = _
  simp only [lift,map_sum,map_smul,smul_eq_mul,Function.comp_apply,hA,map_mul,hb]

theorem rigid_star {U : Finset (Fin n)} (four : U.card = 4)
    (u : Velocity n) (rigid : ∀ i ∈ U, ∀ j ∈ U, pairRate i j u = 0) (a : Fin n) :
    ∃ L : DualCol n, L (P a) = 0 ∧ ∀ i ∈ U, L (P i) = -pairRate a i u := by
  obtain ⟨E,hE⟩ := fourBasis (show Fintype.card ↥U = 4 by simp [four])
    (fun i : U => i.val) Subtype.val_injective
  let R : Col n →ₗ[FieldAt n] Generic.V n :=
    E.constr (FieldAt n) (fun i => augment i.val u)
  have act (i : U) : R (E i) = augment i.val u := E.constr_basis _ _ i
  let T : Form n := (LinearMap.dualMap R)
  have sk : T = -T.flip := by
    apply E.ext
    intro i
    apply E.ext
    intro j
    change E i (R (E j)) = - E j (R (E i))
    rw [act,act,hE,hE,eq_neg_iff_add_eq_zero]
    simpa [P_apply,Bridge.evaluate,rigid _ i.property _ j.property] using
      Bridge.mixed i.val j.val u
  have self : P a (R (P a)) = 0 := by
    have eq : P a (R (P a)) = - P a (R (P a)) :=
      DFunLike.congr_fun (DFunLike.congr_fun sk (P a)) (P a)
    linear_combination eq / 2
  let L : DualCol n := {
    toFun := fun z => P a (R z) + z (augment a u)
    map_add' := by intro x y; simp; ring
    map_smul' := by intro t x; simp; ring }
  refine ⟨L,?_,fun y hy => ?_⟩
  · change P a (R (P a)) + P a (augment a u) = 0
    rw [self,zero_add,P_apply]
    exact Bridge.diagonal _ _
  change P a (R (P y)) + P y (augment a u) = _
  have value : R (P y) = augment y u := by
    simpa only [hE] using act ⟨y,hy⟩
  rw [value,P_apply,P_apply]
  exact Bridge.mixed _ _ _

theorem no_rigid_old {U : Finset (Fin (n+1))} {a : Fin (n+1)}
    (four : U.card = 4) (off : a ∉ U) (u : Velocity (n+1))
    (rigid : ∀ i ∈ U, ∀ j ∈ U, pairRate i j u = 0)
    (old : ∀ i ∈ U, -pairRate a i u ∈ Set.range (renameField a)) :
    ∀ i ∈ U, pairRate a i u = 0 := by
  obtain ⟨L,z,eq⟩ := rigid_star four u rigid a
  have zero := old_linear four off L (fun i m => by rw [eq _ m]; exact old _ m) z
  intro i m
  exact neg_eq_zero.mp ((eq _ m).symm.trans (by rw [zero,LinearMap.zero_apply]))

end Graver.Recipients

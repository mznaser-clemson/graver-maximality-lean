import Graver.Recipients.TwoPairs

/-! Descent and lifting of ten independent symmetric-form tests. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

open Isolated
section Project
variable {S K : Type} [Field S] [Field K]

theorem choose_projection (φ : S →+* K) :
    ∃ f : K →+ K, (∀ x, f x ∈ Set.range φ) ∧ (∀ y, f (φ y) = φ y) ∧
      ∀ y x, f (φ y * x) = φ y * f x := by
  letI := φ.toAlgebra
  obtain ⟨u,hu⟩ : ∃ u : Dual S K, u 1 ≠ 0 := by
    by_contra! bad
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff S (1 : K)).mp bad)
  let p : Dual S K := (u 1)⁻¹ • u
  have hp : p 1 = 1 := by simp [p,inv_mul_cancel₀ hu]
  have lin (y x) : p (φ y * x) = y * p x := by
    change p (algebraMap S K y * x) = _
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  refine ⟨φ.toAddMonoidHom.comp p.toAddMonoidHom,fun x => ⟨p x,rfl⟩,?_,?_⟩
  · intro y
    have := lin y 1
    rw [mul_one,hp,mul_one] at this
    exact congrArg φ this
  · intro y x
    change φ (p (φ y * x)) = _
    rw [lin,map_mul]
    rfl

end Project

variable {n : ℕ} {U : Finset (Fin (n+1))} {e f : Edge (n+1)} {a : Fin (n+1)}

theorem bary_old {i : Fin (n+1)} (ne : i ≠ a) (k : J) :
    bary (pos i) k ∈ Set.range (renameField a) := by
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ne
  exact ⟨bary (pos b) k, by cases k using Fin.cases <;> simp [bary,rename_pos]⟩

theorem project_form (E : Basis J (FieldAt (n+1)) (Col (n+1)))
    (base : ∀ i, P i = lift E (bary (pos i)))
    (q : Form (n+1)) (p : FieldAt (n+1) →+ FieldAt (n+1))
    (lin : ∀ y x, p (renameField a y * x) = renameField a y * p x) :
    ∃ r : Form (n+1),
      (∀ i j, r (E i) (E j) = p (q (E i) (E j))) ∧
      (∀ i j, i ≠ a → j ≠ a → r (P i) (P j) = p (q (P i) (P j))) := by
  let r : Form (n+1) := E.constr (FieldAt (n+1)) (fun i =>
    E.constr (FieldAt (n+1)) (fun j => p (q (E i) (E j))))
  have entry (i j) : r (E i) (E j) = p (q (E i) (E j)) := by
    unfold r
    rw [E.constr_basis,E.constr_basis]
  refine ⟨r,entry,fun i j hi hj => ?_⟩
  rw [base i,base j]
  simp only [lift,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,entry]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨c,hc⟩ := bary_old hj k
  rw [← hc,lin,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨z,hz⟩ := bary_old hi l
  rw [← hz,lin]

set_option maxHeartbeats 1200000 in
theorem tests_old (eight : U.card = 8) (he : onSet U e) (hf : onSet U f) (ne : e ≠ f)
    (off : a ∉ U) (E : Basis J (FieldAt (n+1)) (Col (n+1)))
    (base : ∀ i, P i = lift E (bary (pos i))) (q : Form (n+1)) (sym : ∀ x y, q x y = q y x)
    (diag : ∀ i ∈ U, q (P i) (P i) ∈ Set.range (renameField a))
    (qe : q (P e.val.1) (P e.val.2) ∈ Set.range (renameField a))
    (qf : q (P f.val.1) (P f.val.2) ∈ Set.range (renameField a)) :
    ∀ i j, q (E i) (E j) ∈ Set.range (renameField a) := by
  obtain ⟨p,img,fix,lin⟩ := choose_projection (S:=FieldAt n) (K:=FieldAt (n+1)) (renameField a)
  obtain ⟨r,entry,val⟩ := project_form E base q p lin
  have out (i) (m : i ∈ U) : i ≠ a := fun h => off (h ▸ m)
  have same (i j) (hi : i ∈ U) (hj : j ∈ U)
      (old : q (P i) (P j) ∈ Set.range (renameField a)) :
      r (P i) (P j) = q (P i) (P j) := by
    obtain ⟨x,hx⟩ := old
    rw [val _ _ (out _ hi) (out _ hj),← hx,fix]
  have eq : q = r := by
    apply (test_bijective eight he hf ne E).1
    apply Prod.ext
    · exact funext fun i => (same _ _ i.property i.property (diag _ i.property)).symm
    apply Prod.ext (same _ _ he.1 he.2 qe).symm
    apply Prod.ext (same _ _ hf.1 hf.2 qf).symm
    refine funext fun x => ?_
    change q (E x.val.1) (E x.val.2) - q (E x.val.2) (E x.val.1) =
      r (E x.val.1) (E x.val.2) - r (E x.val.2) (E x.val.1)
    rw [entry,entry,sym,sub_self,sub_self]
  intro i j
  rw [eq,entry]
  exact img _

end Graver.Recipients

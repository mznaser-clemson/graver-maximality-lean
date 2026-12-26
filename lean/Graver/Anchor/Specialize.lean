import Graver.Anchor.Tests
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Generic
open scoped Classical
variable {n : ℕ} {b k l z : Fin (n+1)} {s : FieldAt (n+1)}
  {A : Family (Edge (n+1))} {T : Finset (Fin (n+1))}
set_option maxHeartbeats 1000000

def Stable (b : Fin (n+1)) (d : Row (n+1)) : Prop :=
  ∀ f : FieldAt (n+1) →+ FieldAt (n+1), Several.LinearOver b f →
    ∀ w, d (fun t => f (w t)) = f (d w)

theorem stable_leg (kb : k ≠ b) (zb : z ≠ b) : Stable b (leg z k) := by
  intro f lin w
  exact (Several.press_dot lin zb kb (vel w k)).symm

theorem stable_omega (kb : k ≠ b) (lb : l ≠ b) (zb : z ≠ b)
    (old : s ∈ Set.range (renameField b)) : Stable b (omegaRow k l z s) := by
  obtain ⟨r,rfl⟩ := old
  intro f lin w
  rw [omegaRow,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,map_sub,stable_leg kb zb f lin,stable_leg lb zb f lin,lin]

theorem stable_gap (kb : k ≠ b) (lb : l ≠ b) (zb : z ≠ b)
    (old : s ∈ Set.range (renameField b)) : Stable b (gap k l z s) := by
  obtain ⟨r,rfl⟩ := old
  intro f lin w
  simp only [gap,lengthRate,LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,map_sub,map_neg,map_add,stable_leg kb zb f lin,
    stable_leg zb kb f lin,stable_leg lb zb f lin,stable_leg zb lb f lin]
  rw [lin,map_neg,map_add]

theorem as_point (w : Loads (n+1)) (i k : Fin (n+1)) :
    P i (augment k (functional _ w)) = leg i k w := by
  rw [P_apply]
  change -(∑ j, pos k j * component (functional _ w) k j) + (∑ j, pos i j * component (functional _ w) k j) =
    rel i k ⬝ᵥ vel w k
  simp only [rel,dotProduct,vel,Pi.sub_apply,Several.comp_func,sub_mul,Finset.sum_sub_distrib]
  abel

theorem eval_omega (w : Loads (n+1)) (i k l : Fin (n+1)) (s : FieldAt (n+1)) :
    P i (augment k (functional _ w) - s • augment l (functional _ w)) = omegaRow k l i s w := by
  rw [map_sub,map_smul,as_point,as_point]
  rfl

theorem specialize (off : incl A (oldPairs b)) (kb : k ≠ b) (lb : l ≠ b)
    (size : T.card = 3) (out : b ∉ T) (kt : k ∉ T) (old : s ∈ Set.range (renameField b))
    {d : Row (n+1)} (stable : Stable b d)
    (kill : ∀ w ∈ Full A T, d w = 0 → omegaRow k l b s w = 0)
    (w : Loads (n+1)) (hw : w ∈ Full A T) (dw : d w = 0) (zb : z ≠ b) :
    omegaRow k l z s w = 0 := by
  letI := (renameField b).toAlgebra
  apply (Module.forall_dual_apply_eq_zero_iff (FieldAt n) _).mp
  intro φ
  let f := (renameField b).toAddMonoidHom.comp φ.toAddMonoidHom
  have lin : Several.LinearOver b f := by
    intro a x
    change renameField b (φ (a • x)) = renameField b a * renameField b (φ x)
    rw [map_smul,smul_eq_mul,map_mul]
  let u : Loads (n+1) := fun t => f (w t)
  have hu : u ∈ Full A T := Several.project off φ.toAddMonoidHom
    (fun a x => φ.map_smul a x) ⟨w,hw⟩
  have du : d u = 0 := (stable f lin w).trans (by rw [dw,map_zero])
  let Y := augment k (functional _ u) - s • augment l (functional _ u)
  have eq (j) : P j Y = omegaRow k l j s u := eval_omega _ _ _ _ _
  have base : P b Y = 0 := (eq b).trans (kill u hu du)
  have same (j) (jb : j ≠ b) : P j Y = renameField b (φ (omegaRow k l j s w)) :=
    (eq j).trans (stable_omega kb lb jb old f lin w)
  have rich : ∀ i ∈ insert k T, P i Y ∈ Set.range (renameField b) := by
    intro i hi
    have ne : i ≠ b := fun e => (show b ∉ insert k T by simp [Ne.symm kb,out]) (e ▸ hi)
    exact ⟨_,(same i ne).symm⟩
  have test := Graver.Mixed.old_zero b (insert k T) (by rw [card_insert_of_not_mem kt,size])
    (by simp [Ne.symm kb,out]) Y base rich (P z)
  rw [same _ zb] at test
  exact (renameField b).injective (test.trans (map_zero _).symm)

end Graver.Anchor

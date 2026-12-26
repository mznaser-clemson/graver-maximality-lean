import Graver.SixBridge.Bracket
import Graver.SixBridge.Finish
/-! # Recovering the two endpoint velocities after fixing a triangle -/
noncomputable section
namespace Graver.SixBridge
open Spokes Complete Finset Module Bridge Generic Stack Recipients Isolated Spatial
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {G F : Family (Edge n)} {i v : Fin n} {A B : Finset (Fin n)}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

namespace Data
variable (D : Data G i v)

theorem skew_change (w : Space n) (K : Form n) (skew : ∀ x y, K x y = -K y x) :
    ∃ u ∈ velocities (doubleDelete G i v), D.q.read u = w ∧
      ∀ y (z : Col n), z (augment y u) = D.U y z w - K (P y) z := by
  let f (a : Fin n) := (Module.evalEquiv (FieldAt n) (Aug n)).symm (K (P a))
  have value (a) (z : Col n) : z (f a) = K (P a) z :=
    DFunLike.congr_fun ((Module.evalEquiv (FieldAt n) (Aug n)).apply_symm_apply (K (P a))) z
  have diag (a) : P a (f a) = 0 := by
    rw [value]
    linear_combination skew (P a) (P a) / 2
  have eq := augmented f diag
  have frozen (e : Edge n) : asVelocity f (loadRow e) = 0 := by
    have h := mixed e.val.1 e.val.2 (asVelocity f)
    rw [eq,eq,pair_value] at h
    have r : P e.val.1 (f e.val.2) + P e.val.2 (f e.val.1) = 0 := by
      rw [value,value,skew,neg_add_cancel]
    rw [P_apply,P_apply] at r
    exact neg_eq_zero.mp (h.symm.trans r)
  have valid : asVelocity f ∈ velocities (doubleDelete G i v) :=
    (Twin.vel_iff _ _).mpr (fun e _ => frozen e)
  refine ⟨D.q.move w - asVelocity f,sub_mem (D.q.moves w) valid,?_,?_⟩
  · rw [map_sub,D.q.values,show D.q.read (asVelocity f) = 0 from
      D.q.read_equal (w:=0) (fun e _ => frozen e) |>.trans (map_zero _),sub_zero]
  intro y z
  rw [map_sub,map_sub,eq,value]
  rfl

theorem pin_unique {T : Finset (Fin n)} (size : T.card = 3) (sub : T ⊆ second G i v)
    {a : Fin n} (ha : a ∈ first G i v) (off : a ∉ T)
    {u w : Velocity n} (hu : u ∈ velocities (doubleDelete G i v))
    (hw : w ∈ velocities (doubleDelete G i v)) (pin : ∀ t ∈ T, augment t u = 0)
    (fix : ∀ t ∈ T, augment t w = 0) (read : D.q.read u = D.q.read w) :
    augment a u = augment a w := by
  let S := insert a T
  have four : S.card = 4 := by simp [S,size,off]
  obtain ⟨e,he⟩ := Generic.fourBasis (show Fintype.card ↥S = 4 by simp [four])
    (fun j : S => j.val) Subtype.val_injective
  have same (j : S) : e j (augment a u) = e j (augment a w) := by
    rw [he]
    rcases mem_insert.mp j.property with eq|m
    · rw [eq,P_apply,P_apply]
      exact (Bridge.diagonal a u).trans (Bridge.diagonal a w).symm
    have h := D.q.pair u hu _ _ (first_mem ha) (second_mem (sub m))
    rw [read,D.q.pair w hw _ _ (first_mem ha) (second_mem (sub m))] at h
    have g := mixed a j.val u
    have f := mixed a j.val w
    rw [pin _ m,← h] at g
    rw [fix _ m] at f
    rw [P_apply,P_apply]
    exact add_left_cancel (g.trans f.symm)
  funext j
  let p : Col n := LinearMap.proj j
  change p (augment a u) = p (augment a w)
  rw [← e.sum_repr p]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,same]

theorem obstruction {T : Finset (Fin n)} (size : T.card = 3) (sub : T ⊆ second G i v)
    {a b : Fin n} (ne : a ≠ b) (ha : a ∈ first G i v) (hb : b ∈ first G i v)
    (oa : a ∉ T) (ob : b ∉ T) (X Y : Space n →ₗ[FieldAt n] DualCol n)
    (rank : 3 ≤ finrank (FieldAt n) ↥(LinearMap.range (X.prod Y)))
    (zero : ∀ w, X w (P b) = 0 ∧ Y w (P a) = 0)
    (rep : ∀ w, ∃ u ∈ velocities (doubleDelete G i v), D.q.read u = w ∧
      (∀ t ∈ T, augment t u = 0) ∧ ∀ z : Col n, X w z = z (augment a u) ∧ Y w z = z (augment b u)) :
    False := by
  have perp : Transverse (doubleDelete G i v) T a b := by
    intro u hu pin
    obtain ⟨r,hr,h,fix,m⟩ := rep (D.q.read u)
    obtain ⟨l,t⟩ := zero (D.q.read u)
    rw [D.pin_unique size sub ha oa hu hr pin fix h.symm,
      D.pin_unique size sub hb ob hu hr pin fix h.symm]
    exact ⟨(m (P b)).1.symm.trans l,(m (P a)).2.symm.trans t⟩
  have bound := pair_bound (F:=doubleDelete G i v) (T:=T) ne perp (X.prod Y)
    (by intro w;obtain ⟨u,hu,_,pin,m⟩ := rep w; exact ⟨u,hu,pin,m⟩)
  omega

end Data
end Graver.SixBridge

import Graver.Bridge.Vary

noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset Filter Topology
open Graver.Placement Divisor
variable {n : ℕ} {U X : Finset (Fin n)} {F : Family (Edge n)}
  {v : Fin n} {p : Slot n → ℝ}

def vcol (p : Slot n → ℝ) (i : Fin n) (w : Slot n → ℝ) : Covector where
  toFun z := ∑ k : Fin 3, (z k.castSucc - z 3 * p (i,k)) * w (i,k)
  map_add' := by
    intro x y
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c z
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro k _
    ring

theorem eval_vcol (p w : Slot n → ℝ) (i : Fin n) (q : Three) :
    vcol p i w (Divisor.point q) =
      (q - basePt p i) ⬝ᵥ selectSlots (slots i) w := by
  simp [vcol,Divisor.point,Fin.sum_univ_three,vec3_dotProduct,slots,basePt,selectSlots]
  ring

namespace Anchors
variable (D : Anchors p v)

def fieldOp : (Slot n → ℝ) →ₗ[ℝ] Vec →ₗ[ℝ] Covector where
  toFun w := {
    toFun z := ∑ i, D.L.symm z i • vcol p (D.a i) w
    map_add' := by intro x y; simp [add_smul,sum_add_distrib]
    map_smul' := by intro c x; simp [Finset.smul_sum,smul_smul] }
  map_add' := by
    intro w u
    have e (i) : vcol p i (w+u) = vcol p i w + vcol p i u := by
      ext z; simp [vcol,mul_add,sum_add_distrib]
    apply LinearMap.ext
    intro z
    simp [e,smul_add,sum_add_distrib]
  map_smul' := by
    intro c w
    have e (i) : vcol p i (c • w) = c • vcol p i w := by
      apply LinearMap.ext
      intro z
      simp [vcol,Finset.mul_sum,mul_left_comm]
    apply LinearMap.ext
    intro z
    simp [e,Finset.smul_sum,smul_smul,mul_comm]

theorem at_anchor (w : Slot n → ℝ) (i : Fin 4) :
    D.fieldOp w (columnAt p (D.a i)) = vcol p (D.a i) w := by
  rw [← D.cols]
  simp [fieldOp,basisFrame]

theorem regular_entry (x : Three) {w : Three → Slot n → ℝ}
    (hw : RegularVec (vary p v) x w) (j : Fin 4) :
    Regular (vary p v) x
      (fun y => D.fieldOp (w y) (Divisor.point y) (columnAt p (D.a j))) := by
  have rate (i : Fin 4) : Regular (vary p v) x
      (fun y => vcol p (D.a i) (w y) (columnAt p (D.a j))) := by
    unfold columnAt
    simp only [eval_vcol]
    exact RegularVec.dot ((regular_old (D.off j) x).sub (regular_old (D.off i) x))
      (fun k => hw (D.a i,k))
  simp only [fieldOp,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  exact Regular.sum univ _ fun i => (D.regular_coord x i).mul (rate i)

theorem persist (gen : AlgebraicIndependent ℚ p) {w : Three → Slot n → ℝ}
    (hw : RegularVec (vary p v) (basePt p v) w)
    (kill : D.fieldOp (w (basePt p v)) (columnAt p v) = 0) :
    ∀ᶠ y in 𝓝 (basePt p v), D.fieldOp (w y) (Divisor.point y) = 0 := by
  have hgen : AlgebraicIndependent ℚ (vary p v (basePt p v)) := by rwa [vary_base]
  have a (j) := (D.regular_entry _ hw j).propagate Regular.zero hgen
    (DFunLike.congr_fun kill (columnAt p (D.a j)))
  filter_upwards [Filter.eventually_all.mpr a] with y hy
  apply LinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := D.L.surjective z
  rw [← LinearEquiv.coe_coe,expand D.L.toLinearMap u,map_sum]
  simp only [LinearEquiv.coe_coe,D.cols,map_smul,hy,smul_zero,sum_const_zero,LinearMap.zero_apply]

end Anchors
end Graver.Deletion

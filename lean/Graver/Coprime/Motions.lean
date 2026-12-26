import Graver.Coprime.Pinned
import Graver.Coprime.Coordinates
import Graver.Coprime.Recovery

/-! # Point and velocity transformations for the actual pinned kernel -/

noncomputable section
namespace Graver.Deletion.Coprime.Pinned
open Common Cross Matrix Filter Topology Projective
open Spokes Placement Realization Anchors Persistence
open Graver.Divisor hiding point velocity

def cov : Vec ≃ₗ[ℝ] Covector where
  toFun v := { toFun := fun x => v ⬝ᵥ x
               map_add' := fun _ _ => dotProduct_add _ _ _
               map_smul' := by intro a x; simp [dotProduct_smul] }
  map_add' := by intro u v; apply LinearMap.ext; intro x; exact add_dotProduct u v x
  map_smul' := by intro a v; apply LinearMap.ext; intro x; simp [smul_dotProduct]
  invFun := coordinates
  left_inv := by intro v; funext i; simp [coordinates,dotProduct,basisFrame]
  right_inv := by
    intro f
    apply LinearMap.ext
    intro x
    change coordinates f ⬝ᵥ x = f x
    rw [dotProduct_comm,expand f x]
    rfl

def dual (L : Change) : Change := (cov.trans L.dualMap).trans cov.symm

theorem dual_pairing (L : Change) (u z : Vec) :
    dual L u ⬝ᵥ L.symm z = u ⬝ᵥ z := by
  change cov (cov.symm (L.dualMap (cov u))) (L.symm z) = cov u z
  rw [cov.apply_symm_apply]
  change cov u (L (L.symm z)) = cov u z
  rw [L.apply_symm_apply]

def aug (p u : Three) : Vec := ![u 0,u 1,u 2,-(p ⬝ᵥ u)]

def short (v : Vec) : Three := ![v 0,v 1,v 2]

def shiftPoint (L : Change) (p : Three) : Three := short (point L (Graver.Divisor.point p))

def weight (L : Change) (p : Three) := scale L (Graver.Divisor.point p)

def shiftVel (L : Change) (p u : Three) :=
  short (coordinates (velocity L (Graver.Divisor.point p) (cov (aug p u))))

theorem point_short (v : Vec) (h : v 3 = 1) :
    Graver.Divisor.point (short v) = v := by
  funext i
  fin_cases i <;> simp [Graver.Divisor.point,short,h]

theorem shifted_point {L : Change} {p : Three} (h : weight L p ≠ 0) :
    Graver.Divisor.point (shiftPoint L p) = point L (Graver.Divisor.point p) :=
  point_short _ (point_normalized L _ h)

theorem aug_eval (p u q : Three) :
    cov (aug p u) (Graver.Divisor.point q) = (q-p) ⬝ᵥ u := by
  change aug p u ⬝ᵥ Graver.Divisor.point q = _
  simp [aug,Graver.Divisor.point,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

theorem aug_recover {v : Covector} {p : Three} (h : v (Graver.Divisor.point p) = 0) :
    cov (aug p (short (coordinates v))) = v := by
  apply cov.symm.injective
  rw [cov.symm_apply_apply]
  change _ = coordinates v
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rw [expand v] at h
    simp [Graver.Divisor.point,Fin.sum_univ_four] at h
    simp [aug,short,coordinates,dotProduct,Fin.sum_univ_three]
    linarith

theorem velocity_shift {L : Change} {p : Three} (h : weight L p ≠ 0) (u : Three) :
    cov (aug (shiftPoint L p) (shiftVel L p u)) =
      velocity L (Graver.Divisor.point p) (cov (aug p u)) := by
  apply aug_recover
  rw [shifted_point h]
  exact diagonal _ _ _ (by simp [aug_eval])

theorem undo_weight {L : Change} {p : Three} (h : weight L p ≠ 0) :
    weight L.symm (shiftPoint L p) = (weight L p)⁻¹ := by
  rw [weight,shifted_point h,scale,LinearEquiv.symm_symm,point,map_smul,L.apply_symm_apply]
  simp [Graver.Divisor.point,weight]

theorem undo {L : Change} {p : Three} (h : weight L p ≠ 0) :
    shiftPoint L.symm (shiftPoint L p) = p := by
  have e : Graver.Divisor.point (shiftPoint L.symm (shiftPoint L p)) =
      Graver.Divisor.point p := by
    rw [shifted_point (by rw [undo_weight h];exact inv_ne_zero h)]
    change (weight L.symm (shiftPoint L p))⁻¹ • L (Graver.Divisor.point (shiftPoint L p)) = _
    rw [undo_weight h,inv_inv,shifted_point h]
    exact pull_point L _ h
  have short_point (a : Three) : short (Graver.Divisor.point a) = a := by
    funext i
    fin_cases i <;> rfl
  rw [← short_point (shiftPoint L.symm _),e,short_point]

theorem bar {L : Change} {p q : Three} (hp : weight L p ≠ 0) (hq : weight L q ≠ 0)
    (u v : Three) :
    (shiftPoint L p - shiftPoint L q) ⬝ᵥ (shiftVel L p u - shiftVel L q v) =
      ((weight L p)⁻¹ * (weight L q)⁻¹) * ((p-q) ⬝ᵥ (u-v)) := by
  have h := Projective.bars L (Graver.Divisor.point p) (Graver.Divisor.point q)
    (cov (aug p u)) (cov (aug q v))
  rw [← velocity_shift hp,← velocity_shift hq,← shifted_point hp,← shifted_point hq,
    aug_eval,aug_eval,aug_eval,aug_eval] at h
  simp only [dotProduct_sub,sub_dotProduct,weight] at h ⊢
  linear_combination -h

variable {n : ℕ} {U X : Finset (Fin n)} {B : Family (Edge n)}
  {z w : Slot n → ℝ} {v : Fin n}

def chartPoint (L : Change) (z : Slot n → ℝ) := each (shiftPoint L) z

def allowed (L : Change) (z : Slot n → ℝ) := ∀ i, weight L (xyz z i) ≠ 0

def push (L : Change) (z : Slot n → ℝ) : Space (Slot n) →ₗ[ℝ] Space (Slot n) where
  toFun w j := shiftVel L (xyz z j.1) (xyz w j.1) j.2
  map_add' := by
    intro u w
    have add (p a b : Three) : aug p (a+b) = aug p a + aug p b := by
      funext i
      fin_cases i <;> simp [aug,dotProduct_add,add_comm]
    funext j
    obtain ⟨i,k⟩ := j
    fin_cases k <;> simp [shiftVel,short,coordinates,velocity,add,mul_add]
  map_smul' := by
    intro a w
    have smul (p b : Three) : aug p (a • b) = a • aug p b := by
      funext i
      fin_cases i <;> simp [aug,dotProduct_smul]
    funext j
    obtain ⟨i,k⟩ := j
    fin_cases k <;> simp [shiftVel,short,coordinates,velocity,smul] <;> ring

theorem push_xyz (L : Change) (z w : Slot n → ℝ) (i : Fin n) :
    xyz (push L z w) i = shiftVel L (xyz z i) (xyz w i) := rfl

theorem push_mem {L : Change} (h : allowed L z)
    (hw : w ∈ pinnedKernel (equations U X B) z) :
    push L z w ∈ pinnedKernel (equations U X B) (chartPoint L z) := by
  rintro ⟨j|e,he⟩
  · have zero : xyz w j.1 = 0 := funext fun k => hw ⟨.inl (j.1,k),he⟩
    have eq : xyz (push L z w) j.1 = 0 := by
      rw [push_xyz,zero]
      have a (p) : aug p 0 = 0 := by funext i; fin_cases i <;> simp [aug]
      simp [shiftVel,short,coordinates,velocity,a]
    exact congrFun eq j.2
  · have edge := hw ⟨.inr e,he⟩
    change (Equation.distance (slots e.val.1) (slots e.val.2)).linear z w = 0 at edge
    change (Equation.distance (slots e.val.1) (slots e.val.2)).linear (chartPoint L z) (push L z w) = 0
    rw [rate_formula] at edge ⊢
    change 2 * ((xyz z e.val.1 - xyz z e.val.2) ⬝ᵥ
      (xyz w e.val.1 - xyz w e.val.2)) = 0 at edge
    change 2 * ((shiftPoint L (xyz z e.val.1) - shiftPoint L (xyz z e.val.2)) ⬝ᵥ
      (xyz (push L z w) e.val.1 - xyz (push L z w) e.val.2)) = 0
    rw [push_xyz,push_xyz,bar (h _) (h _)]
    linear_combination ((weight L (xyz z e.val.1))⁻¹ * (weight L (xyz z e.val.2))⁻¹) * edge

theorem inverse_allowed {L : Change} (h : allowed L z) : allowed L.symm (chartPoint L z) := by
  intro i
  rw [chartPoint,at_each,undo_weight (h i)]
  exact inv_ne_zero (h i)

theorem inverse_point {L : Change} (h : allowed L z) :
    chartPoint L.symm (chartPoint L z) = z := by
  funext j
  exact congrFun (undo (h j.1)) j.2

theorem smooth_weight (L : Change) (i : Fin n) :
    Differentiable ℝ (fun z : Slot n → ℝ => weight L (xyz z i)) := by
  intro z
  have d : DifferentiableAt ℝ (fun w => Graver.Divisor.point (xyz w i)) z := by
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j <;> simp [Graver.Divisor.point,xyz,selectSlots,slots] <;> fun_prop
  exact differentiableAt_pi.mp
    (L.symm.toLinearMap.toContinuousLinearMap.differentiableAt.comp _ d) 3

theorem allowed_near {L : Change} (h : allowed L z) :
    ∀ᶠ w in 𝓝 z, allowed L w :=
  eventually_all.mpr fun i => ((smooth_weight L i) z).continuousAt.eventually_ne (h i)

theorem smooth_chartPoint {L : Change} (h : allowed L z) :
    DifferentiableAt ℝ (chartPoint L) z := by
  apply differentiableAt_pi.mpr
  rintro ⟨i,k⟩
  have d : DifferentiableAt ℝ (fun w => Graver.Divisor.point (xyz w i)) z := by
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j <;> simp [Graver.Divisor.point,xyz,selectSlots,slots] <;> fun_prop
  have dp : DifferentiableAt ℝ (fun w => point L (Graver.Divisor.point (xyz w i))) z :=
    (((smooth_weight L i) z).inv (h i)).smul
      (L.symm.toLinearMap.toContinuousLinearMap.differentiableAt.comp _ d)
  fin_cases k
  · exact differentiableAt_pi.mp dp 0
  · exact differentiableAt_pi.mp dp 1
  · exact differentiableAt_pi.mp dp 2

def conjugate (K : Change) (q : Vec) (t : ℝ) (ht : 1+t*(K q) 0 ≠ 0) : Change :=
  (shifted K.symm q t ht).trans K

def sheared (K : Change) (q : Vec) (t : ℝ) (a : Vec) :=
  a - (a 0 / (1+t*(K q) 0)) • (t • K q)

theorem conjugate_symm (K : Change) (q : Vec) (t : ℝ) (ht : 1+t*(K q) 0 ≠ 0)
    (a : Vec) : (conjugate K q t ht).symm a = sheared K q t a := by
  change sheared K q t (K (K.symm a)) = _
  rw [K.apply_symm_apply]

theorem conjugate_near (δ : Selection (equations U X B) z) (K : Change) (q : Vec) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ ht,
      allowed (conjugate K q t ht) z ∧
      (mat δ (chartPoint (conjugate K q t ht) z)).det ≠ 0 := by
  let a := fun i => Graver.Divisor.point (xyz z i)
  let sh := fun i t => sheared K q t (a i)
  have cont (i : Fin n) : ContinuousAt (sh i) 0 := by
    unfold sh sheared
    fun_prop (disch := simp)
  have h0 (i : Fin n) : sh i 0 = a i := by simp [sh,sheared]
  have c (i : Fin n) (j : Fin 4) : ContinuousAt (fun t => sh i t j) 0 :=
    (continuous_apply j).continuousAt.comp (cont i)
  have n0 (i : Fin n) : sh i 0 3 ≠ 0 := by rw [h0]; exact one_ne_zero
  have near := eventually_all.mpr fun i => (c i 3).eventually_ne (n0 i)
  let p : ℝ → Slot n → ℝ := fun t j => short ((sh j.1 t 3)⁻¹ • sh j.1 t) j.2
  have pt : Tendsto p (𝓝 0) (𝓝 z) := by
    have pc : ContinuousAt p 0 := by
      apply continuousAt_pi.mpr
      rintro ⟨i,k⟩
      have h := ((c i 3).inv₀ (n0 i)).smul (cont i)
      fin_cases k
      · exact continuousAt_pi.mp h 0
      · exact continuousAt_pi.mp h 1
      · exact continuousAt_pi.mp h 2
    have e : p 0 = z := by
      funext j
      obtain ⟨i,k⟩ := j
      fin_cases k <;> simp [p,h0,a,short,Graver.Divisor.point] <;> rfl
    exact e ▸ pc.tendsto
  filter_upwards [near,pt.eventually (open_pivot δ δ.nonsingular)] with t hn hp
  intro ht
  constructor
  · intro i
    rw [weight,scale,conjugate_symm]
    exact hn i
  · have eq : chartPoint (conjugate K q t ht) z = p t := by
      funext j
      simp only [chartPoint,each,shiftPoint,point,scale,conjugate_symm,p,sh,a]
    rwa [eq]

/-- Choose K as the matrix of the four anchor columns. In the
transformed position chart the inverse is L, in anchor coordinates T. -/
theorem first_scale (K : Change) (p : Three) :
    scale K.symm (K.symm (Graver.Divisor.point p)) ≠ 0 := by
  rw [scale,LinearEquiv.symm_symm,K.apply_symm_apply]
  exact one_ne_zero

def velocityField (p : Three) : Three →ₗ[ℝ] Vec where
  toFun := aug p
  map_add' := by
    intro u v
    funext i
    fin_cases i <;> simp [aug,dotProduct_add,add_comm]
  map_smul' := by
    intro r u
    funext i
    fin_cases i <;> simp [aug,dotProduct_smul]

def rawField (δ : Selection (equations U X B) z)
    (F : Three → Slot n → ℝ) (i : Fin n) : Persistence.Field :=
  fun y => (velocityField (xyz (F y) i)).comp
    ((selectSlots (slots i)).toLinearMap.comp (raw δ (F y)))

theorem rawField_reg (δ : Selection (equations U X B) z)
    (F : Three → Slot n → ℝ) (i : Fin n) : RegularMap F 0 (rawField δ F i) := by
  intro j
  have ru : RegularVec F 0 (fun y => xyz (raw δ (F y) (Pi.single j 1)) i) :=
    fun k => raw_regular δ F j (i,k)
  intro k
  fin_cases k
  · exact ru 0
  · exact ru 1
  · exact ru 2
  · exact ((label_reg (F:=F) (slots i)).dot ru).neg

theorem dual_aug (K : Change) (p u : Three) :
    dual K (aug p u) = coordinates ((cov (aug p u)).comp K.toLinearMap) := rfl

theorem cov_test (e : BasisAt z U X B) (i : Fin n) (s : Motion) :
    cov (aug (xyz z i) (motion e i s)) = (test e i).flip s := by
  apply LinearMap.ext
  intro a
  change aug (xyz z i) (motion e i s) ⬝ᵥ a = test e i a s
  rw [test_homogeneous]
  simp [aug,xyz,motion,selectSlots,slots,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

theorem dual_push {K T : Change} {p : Three} (hn : weight (T.trans K) p ≠ 0)
    (u : Three) :
    weight (T.trans K) p • dual T.symm (aug (shiftPoint (T.trans K) p)
      (shiftVel (T.trans K) p u)) = dual K (aug p u) := by
  rw [dual_aug,velocity_shift hn,dual_aug]
  funext i
  change weight (T.trans K) p * ((weight (T.trans K) p)⁻¹ *
    cov (aug p u) (K (T (T.symm (basisFrame i))))) = _
  rw [T.apply_symm_apply,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  rfl

theorem dual_back {K T : Change} {p : Three} (hn : weight (T.trans K).symm p ≠ 0)
    (u : Three) :
    weight (T.trans K).symm p • dual K (aug (shiftPoint (T.trans K).symm p)
      (shiftVel (T.trans K).symm p u)) = dual T.symm (aug p u) := by
  rw [dual_aug,velocity_shift hn,dual_aug]
  funext i
  change weight (T.trans K).symm p * ((weight (T.trans K).symm p)⁻¹ *
    cov (aug p u) (T.symm (K.symm (K (basisFrame i))))) = _
  rw [K.symm_apply_apply,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  rfl

end Graver.Deletion.Coprime.Pinned

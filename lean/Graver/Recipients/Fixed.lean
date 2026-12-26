import Graver.Recipients.Separate

/-! A row with a fixed direction reduces the quadratic family on its
kernel to a linear factor. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

variable [CharZero K] {R : Submodule K (Row K Z W)} {Q : Quad K Z W} {A B C : Row K Z W}
    {x y : Z} {u v r s : W} {E : Submodule K W}

omit [CharZero K] in
theorem det_restrict {a b c : Dual K W} (nz : a u ≠ 0) (ar : a r = 0) (as' : a s = 0)
    (h : det a b c u r s = 0) : Minor b c r s = 0 := by
  apply (mul_eq_zero.mp (show a u * Minor b c r s = 0 from ?_)).resolve_left nz
  simp only [det,Minor,ar,as'] at h
  unfold Minor
  linear_combination h

theorem restricted_linear (low : Small R Q) (hc : C ∈ R)
    (nz : C x u ≠ 0) (fixed : ∀ z w, C z w * C x u = C z u * C x w)
    (ha : A ∈ R) (hb : B ∈ R)
    (hr : r ∈ LinearMap.ker (C x)) (hs : s ∈ LinearMap.ker (C x)) :
    ∀ z, Minor (A z) (B z) r s = 0 := by
  have zero (z w) (h : C x w = 0) : C z w = 0 :=
    (mul_eq_zero.mp (by rw [fixed,h,mul_zero] : C z w * C x u = 0)).resolve_right nz
  have reg (z) (n : C z u ≠ 0) : Minor (A z) (B z) r s = 0 :=
    det_restrict n (zero _ _ hr) (zero _ _ hs) ((low C hc A ha z u r s).2 B hb)
  intro z
  by_cases h : C z u = 0
  · have p := reg (z+x) (by simp [h,nz])
    have m := reg (z-x) (by simp [h,nz])
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,Minor] at p m
    have a := reg x nz
    unfold Minor at a ⊢
    linear_combination (p+m)/2 - a
  exact reg z h

theorem restricted_quadratic (low : Small R Q) (hc : C ∈ R)
    (nz : C x u ≠ 0) (fixed : ∀ z w, C z w * C x u = C z u * C x w)
    (ha : A ∈ R) (hr : r ∈ LinearMap.ker (C x)) (hs : s ∈ LinearMap.ker (C x)) :
    ∀ z, Q z z r * A z s = Q z z s * A z r := by
  have zero (z w) (h : C x w = 0) : C z w = 0 :=
    (mul_eq_zero.mp (by rw [fixed,h,mul_zero] : C z w * C x u = 0)).resolve_right nz
  have reg (z) (n : C z u ≠ 0) : Minor (A z) (Q z z) r s = 0 :=
    det_restrict n (zero _ _ hr) (zero _ _ hs) (low C hc A ha z u r s).1
  intro z
  by_cases h : C z u = 0
  · have p := reg (z+x) (by simp [h,nz])
    have m := reg (z-x) (by simp [h,nz])
    have a := reg (z+x+x) (by simp [h,← two_mul,nz])
    have b := reg (z-x-x) (by simp [h,sub_eq_add_neg,← two_mul,nz])
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,Minor] at p m a b
    linear_combination -(4*p+4*m-a-b)/6
  have e := reg z h
  unfold Minor at e
  linear_combination -e

def cutQuad (Q : Quad K Z W) (T : Submodule K W) : Quad K Z T where
  toFun z := T.subtype.dualMap.comp (Q z)
  map_add' := by intro x y; ext; simp
  map_smul' := by intro a x; ext; simp

theorem polar_zero (sym : ∀ y z, Q y z = Q z y) (diag : ∀ z, Q z z u = 0) :
    ∀ y z, Q y z u = 0 := by
  intro y z
  have eq := diag (y+z)
  simp only [map_add,LinearMap.add_apply,sym z y,diag] at eq
  linear_combination eq/2

theorem rich [FiniteDimensional K W] (T : Submodule K W) (sub : E ≤ T)
    (dim : finrank K E = 2) (sym : ∀ y z, Q y z = Q z y)
    (inj : ∀ w ∈ E, (∀ y z, Q y z w = 0) → w = 0) :
    TwoDirections (cutQuad Q T) := by
  obtain ⟨p,_,np⟩ := nonzero_kernel dim.ge 0
  obtain ⟨z,nz⟩ : ∃ z, Q z z p.val ≠ 0 := by
    by_contra! bad
    exact np (Subtype.ext (inj _ p.property (polar_zero sym bad)))
  obtain ⟨q,hq,nq⟩ := nonzero_kernel dim.ge ((Q z z).comp E.subtype)
  change Q z z q.val = 0 at hq
  obtain ⟨y,ny⟩ : ∃ y, Q y y q.val ≠ 0 := by
    by_contra! bad
    exact nq (Subtype.ext (inj _ q.property (polar_zero sym bad)))
  refine ⟨z,y,⟨_,sub p.property⟩,⟨_,sub q.property⟩,?_⟩
  change Q z z p.val * Q y y q.val ≠ Q z z q.val * Q y y p.val
  rw [hq,zero_mul]
  exact mul_ne_zero nz ny

theorem fixed_factor [FiniteDimensional K W] (low : Small R Q)
    (detect : Detects R) (dim : finrank K W = 4) (van : ∀ L ∈ R, ∀ w ∈ E, L x w = 0)
    (two : finrank K E = 2) (sym : ∀ y z, Q y z = Q z y)
    (inj : ∀ w ∈ E, (∀ y z, Q y z w = 0) → w = 0) (fixed' : FixedAt R x) :
    ∃ (T : Submodule K W) (A : Row K Z W) (l : Dual K Z), E ≤ T ∧
      3 ≤ finrank K T ∧ (∀ w ∈ T, (∀ z, A z w = 0) → w = 0) ∧
      ∀ w ∈ T, ∀ y z, 2 * Q y z w = l y * A z w + l z * A y w := by
  obtain ⟨C,hc,u,nz,fixed⟩ := fixed'
  let T := LinearMap.ker (C x)
  have big : 3 ≤ finrank K T := scalar_kernel dim _
  have sub : E ≤ T := fun w hw => van C hc w hw
  obtain ⟨A,ha,_,ai⟩ := restrict_factor detect (show 2 ≤ finrank K T by omega)
    (fun _ a _ b z _ _ r s => restricted_linear low hc nz fixed a b r s z)
  let D := T.subtype.dualMap.comp A
  have ne : D ≠ 0 := by
    intro z
    obtain ⟨r,_,nr⟩ := nonzero_kernel (show 2 ≤ finrank K T by omega) 0
    apply nr
    refine Subtype.ext (ai r.val r.property (fun y => ?_))
    exact DFunLike.congr_fun (DFunLike.congr_fun z y) r
  have sy : ∀ y z, cutQuad Q T y z = cutQuad Q T z y := by
    intro y z
    ext w
    exact DFunLike.congr_fun (sym y z) w.val
  have wedge : WedgeZero (cutQuad Q T) D :=
    fun z m n => restricted_quadratic low hc nz fixed ha m.property n.property z
  obtain ⟨l,hl⟩ := wedgeFactor _ _ sy (rich T sub two sym inj) wedge ne
  exact ⟨T,A,l,sub,big,ai,fun w hw y z => hl y z ⟨w,hw⟩⟩

end Plane
end Graver.Recipients

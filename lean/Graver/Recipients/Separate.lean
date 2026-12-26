import Graver.Recipients.Triple

/-! Either a row has a fixed direction, or two evaluations give
complementary row planes. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

variable {R : Submodule K (Row K Z W)} {Q : Quad K Z W} {A B C : Row K Z W}
    {x y : Z} {u v r s : W} {E : Submodule K W}

def Detects (R : Submodule K (Row K Z W)) : Prop :=
  ∀ w, (∀ A ∈ R, ∀ z, A z w = 0) → w = 0

theorem detects [CharZero K] (low : Small R Q) (ha : A ∈ R) (hb : B ∈ R)
    (fr : Frame (A x) (B x) u v) (sym : ∀ y z, Q y z = Q z y)
    (joint : ∀ w, (∀ C ∈ R, ∀ z, C z w = 0) → (∀ y z, Q y z w = 0) → w = 0) :
    Detects R := by
  intro w hw
  have diag : ∀ z, Q z z w = 0 := by
    refine dense A B u v x fr.nonzero (fun z => Q z z w)
      (fun z => ⟨Q x x w,Q z x w + Q x z w,fun t => by simp; ring⟩) ?_
    intro z nz
    obtain ⟨p,q,f⟩ := normalize' nz
    exact f.zero (low.extra ha hb z p q f) (hw A ha z) (hw B hb z)
  apply joint w hw
  intro y z
  have eq := diag (y+z)
  simp only [map_add,LinearMap.add_apply,sym z y,diag] at eq
  linear_combination eq/2

theorem simultaneous [CharZero K] (A B C D : Row K Z W)
    (nz : Minor (A x) (B x) u v ≠ 0) (nz' : Minor (C y) (D y) r s ≠ 0) :
    ∃ t : K, Minor ((A+t • C) x) ((B+t • D) x) u v ≠ 0 ∧
      Minor ((A+t • C) y) ((B+t • D) y) r s ≠ 0 := by
  by_contra! bad
  let cross (z : Z) (i j : W) := A z i * D z j + C z i * B z j -
    A z j * D z i - C z j * B z i
  apply nz'
  apply quad_corner _ (cross x u v) (Minor (C x) (D x) u v)
    (Minor (A y) (B y) r s) (cross y r s) _ nz
  intro t ne
  have eq (z : Z) (i j : W) : Minor ((A+t • C) z) ((B+t • D) z) i j =
      Minor (A z) (B z) i j + t * cross z i j + t^2 * Minor (C z) (D z) i j := by
    simp [Minor,cross]; ring
  rw [← eq]
  exact bad t (by rwa [eq])

def DisjointPair (R : Submodule K (Row K Z W)) : Prop :=
  ∃ A ∈ R, ∃ B ∈ R, ∃ x y, Separate A B x y

theorem separate_on [CharZero K] (ha : A ∈ R) (hb : B ∈ R)
    (fr : Frame (A x) (B x) u v) (hc : C ∈ R) {D : Row K Z W} (hd : D ∈ R)
    (van : ∀ L ∈ R, ∀ w ∈ E, L x w = 0) (mr : r ∈ E) (ms : s ∈ E)
    (second : Minor (C y) (D y) r s ≠ 0) : DisjointPair R := by
  obtain ⟨t,h,j⟩ := simultaneous A B C D fr.nonzero second
  obtain ⟨p,q,f⟩ := normalize' h
  have a := R.add_mem ha (R.smul_mem t hc)
  have b := R.add_mem hb (R.smul_mem t hd)
  exact ⟨_,a,_,b,x,y,p,q,r,s,f,van _ a _ mr,van _ a _ ms,van _ b _ mr,van _ b _ ms,j⟩

theorem nonzero_kernel [FiniteDimensional K W] (dim : 2 ≤ finrank K W)
    (f : Dual K W) : ∃ w : W, f w = 0 ∧ w ≠ 0 := by
  have eq := f.finrank_range_add_finrank_ker
  have le := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_self] at le
  have nz : LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at eq
    omega
  obtain ⟨w,m,n⟩ := exists_mem_ne_zero_of_ne_bot nz
  exact ⟨w,m,n⟩

def restrict (E : Submodule K W) (A : R) : E →ₗ[K] Dual K Z :=
  A.val.flip.comp E.subtype

theorem restrict_factor [FiniteDimensional K W] (detect : Detects R)
    (dim : 2 ≤ finrank K E)
    (one : ∀ A ∈ R, ∀ B ∈ R, ∀ z r s, r ∈ E → s ∈ E → Minor (A z) (B z) r s = 0) :
    ∃ C ∈ R, (∀ A ∈ R, ∃ c : K, ∀ z, ∀ w ∈ E, A z w = c * C z w) ∧
      (∀ w ∈ E, (∀ z, C z w = 0) → w = 0) := by
  have h : RankOne (restrict (R:=R) E) := fun i j r s z =>
    sub_eq_zero.mp (one i.val i.property j.val j.property z _ _ r.property s.property)
  have rich (f : Dual K E) : ∃ v : E, f v = 0 ∧ ∃ i z, restrict (R:=R) E i v z ≠ 0 := by
    obtain ⟨w,hw,nw⟩ := nonzero_kernel dim f
    refine ⟨w,hw,?_⟩
    by_contra! bad
    apply nw
    exact Subtype.ext (detect w.val (fun A ha z => bad ⟨A,ha⟩ z))
  obtain ⟨c,j,_,act⟩ := constant_column _ h rich
  have eq (A) (ha : A ∈ R) (z) (w) (hw : w ∈ E) : A z w = c ⟨A,ha⟩ * j.val z w :=
    DFunLike.congr_fun (DFunLike.congr_fun (act ⟨A,ha⟩) ⟨w,hw⟩) z
  refine ⟨j.val,j.property,fun A ha => ⟨_,eq A ha⟩,fun w hw van => detect w ?_⟩
  intro A ha z
  rw [eq A ha z _ hw,van,mul_zero]

theorem rich_pair [FiniteDimensional K W] (dim : 2 ≤ finrank K E)
    (inj : ∀ w ∈ E, (∀ z, C z w = 0) → w = 0) :
    ∃ r ∈ E, ∃ s ∈ E, ∃ z t, Minor (C.flip r) (C.flip s) z t ≠ 0 := by
  obtain ⟨r,_,nr⟩ := nonzero_kernel dim 0
  obtain ⟨z,nz⟩ : ∃ z, C z r.val ≠ 0 := by
    by_contra! bad
    exact nr (Subtype.ext (inj _ r.property bad))
  obtain ⟨s,hs,ns⟩ := nonzero_kernel dim ((C z).comp E.subtype)
  change C z s.val = 0 at hs
  obtain ⟨t,nt⟩ : ∃ t, C t s.val ≠ 0 := by
    by_contra! bad
    exact ns (Subtype.ext (inj _ s.property bad))
  exact ⟨_,r.property,_,s.property,z,t,by simp [Minor,hs,nz,nt]⟩

theorem two_minors [CharZero K] {a b c d : Dual K Z} (p : Minor a b x y ≠ 0)
    {z t : Z} (q : Minor c d z t ≠ 0) : ∃ x y, Minor a b x y ≠ 0 ∧ Minor c d x y ≠ 0 := by
  by_contra! bad
  let f (a b : Dual K Z) := a x * b t + a z * b y - a y * b z - a t * b x
  have eq (a b : Dual K Z) (u : K) :
      Minor a b (x+u • z) (y+u • t) = Minor a b x y + u * f a b + u^2 * Minor a b z t := by
    simp [Minor,f]; ring
  apply q
  apply quad_corner _ (f a b) (Minor a b z t) (Minor c d x y) (f c d) _ p
  intro u n
  rw [← eq]
  exact bad _ _ (by rwa [eq])

theorem complementary (ha : A ∈ R) (hb : B ∈ R)
    (mr : r ∈ E) (ms : s ∈ E) (van : ∀ z, ∀ w ∈ E, B z w = 0)
    (p : Minor (A.flip r) (A.flip s) x y ≠ 0) (q : Minor (B.flip u) (B.flip v) x y ≠ 0) :
    DisjointPair R := by
  have p' : Minor (A x) (A y) r s ≠ 0 := by simpa [Minor,mul_comm] using p
  have q' : Minor (B x) (B y) u v ≠ 0 := by simpa [Minor,mul_comm] using q
  obtain ⟨j,hj,k,hk,g⟩ := normalize p' E mr ms
  obtain ⟨l,m,h⟩ := normalize' q'
  have bj := van x j hj
  have bk := van x k hk
  have cy := van y k hk
  refine ⟨A,ha,B,hb,x,y,j,l-A x l • j,k,m-A x m • j,?_,g.av,?_,bk,?_,?_⟩
  · constructor <;> simp [g.au,bj,h.au]
  · simp [g.au]
  · simp [bj,h.av]
  simp [Minor,cy,g.bv,van y j hj,h.bv]

def FixedAt (R : Submodule K (Row K Z W)) (x : Z) : Prop :=
  ∃ C ∈ R, ∃ u, C x u ≠ 0 ∧ ∀ z w, C z w * C x u = C z u * C x w

theorem alternative [FiniteDimensional K W] [CharZero K]
    (detect : Detects R) (ha : A ∈ R) (hb : B ∈ R) (fr : Frame (A x) (B x) u v)
    (van : ∀ L ∈ R, ∀ w ∈ E, L x w = 0) (dim : finrank K E = 2) :
    DisjointPair R ∨ FixedAt R x := by
  by_cases sep : DisjointPair R
  · exact .inl sep
  right
  have one (C) (hc : C ∈ R) (D) (hd : D ∈ R) (z r s) (mr : r ∈ E) (ms : s ∈ E) :
      Minor (C z) (D z) r s = 0 := by
    by_contra n
    exact sep (separate_on ha hb fr hc hd van mr ms n)
  obtain ⟨C,hc,prop,inj⟩ := restrict_factor detect dim.ge one
  obtain ⟨r,mr,s,ms,z,t,rich⟩ := rich_pair dim.ge inj
  obtain ⟨α,a⟩ := prop A ha
  obtain ⟨β,b⟩ := prop B hb
  obtain ⟨D,hd,van',w,nw⟩ : ∃ D ∈ R, (∀ y, ∀ r ∈ E, D y r = 0) ∧ ∃ w, D x w ≠ 0 := by
    have hA : A - α • C ∈ R := by
      rw [show A - α • C = A + (-α) • C by ext; simp [sub_eq_add_neg]]
      exact R.add_mem ha (R.smul_mem _ hc)
    have hB : B - β • C ∈ R := by
      rw [show B - β • C = B + (-β) • C by ext; simp [sub_eq_add_neg]]
      exact R.add_mem hb (R.smul_mem _ hc)
    by_cases nz : ∃ w, (A - α • C) x w ≠ 0
    · refine ⟨A - α • C,hA,?_,nz⟩
      exact fun y r m => sub_eq_zero.mpr (a y r m)
    push_neg at nz
    have eq := nz u
    simp [fr.au] at eq
    have n : C x u ≠ 0 := by intro h; simp [h] at eq
    by_cases nβ : β = 0
    · exact ⟨B,hb,fun y r m => by rw [b y r m,nβ,zero_mul],v,by rw [fr.bv]; exact one_ne_zero⟩
    exact ⟨B - β • C,hB,fun y r m => sub_eq_zero.mpr (b y r m),u,
      by simp [fr.bu,n,nβ]⟩
  refine ⟨D,hd,w,nw,fun y p => ?_⟩
  apply Classical.byContradiction
  intro bad
  have q : Minor (D.flip p) (D.flip w) y x ≠ 0 := by
    simpa only [Minor,LinearMap.flip_apply,ne_eq,sub_eq_zero,mul_comm (D x p)] using bad
  obtain ⟨y',x',p',q'⟩ := two_minors rich q
  exact sep (complementary hc hd mr ms van' p' q')

end Plane
end Graver.Recipients

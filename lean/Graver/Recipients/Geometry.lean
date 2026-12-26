import Graver.Recipients.Fixed
import Graver.Recipients.FreshStack

/-! The only geometric inputs to the two-row reduction are independent
columns and a mixed term on every triangle of the anchor list. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

def Generic (P : I → Z) (F : Type) [Field F] [Module F Z] : Prop :=
  ∀ T : Finset I, T.card ≤ 4 → LinearIndependent F (fun i : T => P i.val)

variable {P : I → Z} {U : Finset I} {p : I}
    {R : Submodule K (Row K Z W)} {Q : Quad K Z W} {E : Submodule K W}

theorem annihilator_bound [FiniteDimensional K Z] [FiniteDimensional K W]
    (dimZ : finrank K Z = 4) (gen : Generic P K) (T : Finset I) (small : T.card ≤ 4)
    (L : W →ₗ[K] Dual K Z) (inj : Function.Injective L)
    (van : ∀ w, ∀ i ∈ T, L w (P i) = 0) : finrank K W + T.card ≤ 4 := by
  let S := span K (Set.range (fun i : T => P i.val))
  have inc : LinearMap.range L ≤ S.dualAnnihilator := by
    rintro _ ⟨w,rfl⟩
    apply (mem_dualAnnihilator _).mpr
    change S ≤ LinearMap.ker (L w)
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact van w _ i.property
  have le := Submodule.finrank_mono inc
  have rank := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have eq : finrank K S = T.card := by
    unfold S
    rw [finrank_span_eq_card (gen _ small),Fintype.card_coe]
  rw [LinearMap.finrank_range_of_inj inj] at le
  omega

theorem full_columns [FiniteDimensional K Z] (dimZ : finrank K Z = 4)
    (gen : Generic P K) (four : U.card = 4)
    {V : Type} [AddCommGroup V] [Module K V] (L : Z →ₗ[K] V)
    (van : ∀ i ∈ U, L (P i) = 0) : L = 0 := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < U.card by omega)
  letI : Nonempty ↥U := ⟨⟨j,hj⟩⟩
  have top := (gen U four.le).span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_coe,four,dimZ])
  apply LinearMap.ker_eq_top.mp
  apply top_le_iff.mp
  rw [← top]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact van i.val i.property

structure Source (P : I → Z) (U : Finset I) (p : I)
    (E : Submodule K W) (R : Submodule K (Row K Z W)) (Q : Quad K Z W) : Prop where
  dimZ : finrank K Z = 4
  gen : Generic P K
  four : U.card = 4
  off : p ∉ U
  dim : finrank K W = 4
  two : finrank K E = 2
  sym : ∀ y z, Q y z = Q z y
  diag : ∀ i ∈ U, ∀ w, Q (P i) (P i) w = 0
  van : ∀ L ∈ R, ∀ w ∈ E, L (P p) w = 0
  inj : ∀ w ∈ E, (∀ y z, Q y z w = 0) → w = 0
  joint : ∀ w, (∀ C ∈ R, ∀ z, C z w = 0) → (∀ y z, Q y z w = 0) → w = 0
  triangle : ∀ T : Finset I, T.card = 3 → T ⊆ U →
    ∃ w ∈ E, ∃ i ∈ T, ∃ j ∈ T, Q (P i) (P j) w ≠ 0
  low : Small R Q
  pivot : ∃ A ∈ R, ∃ B ∈ R, ∃ u v, Frame (A (P p)) (B (P p)) u v

variable [FiniteDimensional K W] [FiniteDimensional K Z] [CharZero K]

namespace Source
variable (g : Source P U p E R Q)
include g

omit [FiniteDimensional K W] [FiniteDimensional K Z] in
theorem detect : Detects R := by
  obtain ⟨A,ha,B,hb,u,v,fr⟩ := g.pivot
  exact detects g.low ha hb fr g.sym g.joint

theorem line_impossible (T : Submodule K W) (A : Row K Z W) (l : Dual K Z)
    (sub : E ≤ T) (big : 3 ≤ finrank K T ∨ T = E ∧ A ∈ R)
    (inj : ∀ w ∈ T, (∀ z, A z w = 0) → w = 0)
    (id : ∀ w ∈ T, ∀ y z, 2 * Q y z w = l y * A z w + l z * A y w) : False := by
  let S := U.filter (fun i => l (P i) = 0)
  have small : S.card < 3 := by
    by_contra! big
    obtain ⟨V,sv,three⟩ := exists_subset_card_eq big
    obtain ⟨w,hw,i,hi,j,hj,nz⟩ := g.triangle V three (sv.trans (filter_subset _ _))
    have eq := id w (sub hw) (P i) (P j)
    rw [(mem_filter.mp (sv hi)).2,(mem_filter.mp (sv hj)).2] at eq
    apply nz
    linear_combination eq/2
  have two : 1 < (U \ S).card := by
    rw [card_sdiff (show S ⊆ U from filter_subset _ _),g.four]
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp two
  have zero (i) (m : i ∈ U \ S) (w : T) : A (P i) w.val = 0 := by
    obtain ⟨hi,n⟩ := mem_sdiff.mp m
    have nz : l (P i) ≠ 0 := fun z => n (mem_filter.mpr ⟨hi,z⟩)
    have e := id w.val w.property (P i) (P i)
    rw [g.diag _ hi] at e
    apply (mul_eq_zero.mp (show l (P i) * A (P i) w.val = 0 from ?_)).resolve_left nz
    linear_combination -e/2
  let L := A.flip.comp T.subtype
  have li : Function.Injective L := by
    intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply inj _ (T.sub_mem x.property y.property)
    intro z
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun eq z)
  have count := fun V small => annihilator_bound g.dimZ g.gen V small L li
  rcases big with h|⟨rfl,m⟩
  · have h' := count {i,j} (by simp [ne]) (by
      intro w t ht
      rcases (show t = i ∨ t = j by simpa using ht) with rfl|rfl
      · exact zero _ hi w
      exact zero _ hj w)
    rw [card_pair ne] at h'
    omega
  have np : p ∉ ({i,j} : Finset I) := by
    intro m
    exact g.off (insert_subset (mem_sdiff.mp hi).1
      (singleton_subset_iff.mpr (mem_sdiff.mp hj).1) m)
  have cnt : ({p,i,j} : Finset I).card = 3 := by rw [card_insert_of_not_mem np,card_pair ne]
  have h' := count {p,i,j} (by omega) (by
    intro w t ht
    rcases (show t = p ∨ t = i ∨ t = j by simpa using ht) with rfl|rfl|rfl
    · exact g.van _ m _ w.property
    · exact zero _ hi w
    exact zero _ hj w)
  have := g.two
  omega

theorem planes : DisjointPair R := by
  obtain ⟨A,ha,B,hb,u,v,fr⟩ := g.pivot
  rcases alternative g.detect ha hb fr g.van g.two with h|h
  · exact h
  obtain ⟨T,C,l,s,big,inj,id⟩ :=
    fixed_factor g.low g.detect g.dim g.van g.two g.sym g.inj h
  exact (g.line_impossible T C l s (.inl big) inj id).elim

end Source

structure Reduction (P : I → Z) (U : Finset I) (R : Submodule K (Row K Z W))
    (Q : Quad K Z W) where
  A : Row K Z W
  B : Row K Z W
  ha : A ∈ R
  hb : B ∈ R
  l : Dual K Z
  m : Dual K Z
  rows : ∀ C ∈ R, ∃ a b : K, C = a • A + b • B
  eq : ∀ y z w, Q y z w =
    l y * A z w + m y * B z w + l z * A y w + m z * B y w
  rich : ∃ i ∈ U, ∃ j ∈ U, Minor l m (P i) (P j) ≠ 0

namespace Source
variable (g : Source P U p E R Q)
include g

theorem no_multiple (A B : Row K Z W) (ha : A ∈ R) (hb : B ∈ R)
    (l m : Dual K Z)
    (eq : ∀ y z w, Q y z w = l y * A z w + m y * B z w + l z * A y w + m z * B y w)
    (dep : ∀ i ∈ U, ∀ j ∈ U, Minor l m (P i) (P j) = 0)
    (i : I) (hi : i ∈ U) (nz : l (P i) ≠ 0) : False := by
  let a := m (P i) / l (P i)
  have em : m = a • l := by
    apply sub_eq_zero.mp
    apply full_columns g.dimZ g.gen g.four
    intro j hj
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_zero]
    unfold a
    rw [div_mul_eq_mul_div,eq_div_iff nz]
    have := dep _ hi _ hj
    unfold Minor at this
    linear_combination this
  let C := A + a • B
  have hc : C ∈ R := R.add_mem ha (R.smul_mem a hb)
  have factor (y z w) : Q y z w = l y * C z w + l z * C y w := by
    rw [eq,em]
    simp [C]; ring
  apply g.line_impossible E C ((2:K) • l) le_rfl (.inr ⟨rfl,hc⟩)
  · intro w hw vanish
    exact g.inj w hw (fun y z => by rw [factor,vanish,vanish]; ring)
  intro w _ y z
  rw [factor]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  ring

theorem reduce : Nonempty (Reduction P U R Q) := by
  obtain ⟨A,ha,B,hb,x,y,sep⟩ := g.planes
  obtain ⟨l,m,eq⟩ := quadratic sep (g.low.extra ha hb) g.sym
  refine ⟨⟨A,B,ha,hb,l,m,fun _ hc => linear sep (g.low.ordinary ha hb hc),eq,?_⟩⟩
  by_contra! bad
  have zl : l = 0 := full_columns g.dimZ g.gen g.four l (fun i hi =>
    Classical.byContradiction (g.no_multiple A B ha hb l m eq bad i hi))
  have eq' (y z w) : Q y z w = m y * B z w + l y * A z w + m z * B y w + l z * A y w := by
    rw [eq]; ring
  have dep (i) (hi : i ∈ U) (j) (hj : j ∈ U) : Minor m l (P i) (P j) = 0 := by simp [Minor,zl]
  have zm : m = 0 := full_columns g.dimZ g.gen g.four m (fun i hi =>
    Classical.byContradiction (g.no_multiple B A hb ha m l eq' dep i hi))
  obtain ⟨w,_,nw⟩ := nonzero_kernel g.two.ge 0
  exact nw (Subtype.ext (g.inj _ w.property (fun y z => by simp [eq,zl,zm])))

end Source

end Plane
end Graver.Recipients

import Graver.Recipients.Squares

/-! A rank-one matrix of linear forms with a small common kernel
has a single constant column of multipliers. -/
noncomputable section
namespace Graver.Recipients
open Stack Spatial Generic Module Finset Submodule
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

section Abstract
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

/-- All two-row minors vanish identically. -/
def RankOne (M : I → W →ₗ[K] Dual K Z) : Prop :=
  ∀ i j u v z, M i u z * M j v z = M i v z * M j u z

private theorem product_zero (f g : Dual K Z) (h : ∀ z, f z * g z = 0)
    (x : Z) (ne : f x ≠ 0) : g = 0 := by
  have ex := (mul_eq_zero.mp (h x)).resolve_left ne
  apply LinearMap.ext
  intro y
  change g y = 0
  by_cases nz : f y = 0
  · have eq := h (x+y)
    rw [map_add,map_add,nz,ex,add_zero,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left ne
  exact (mul_eq_zero.mp (h y)).resolve_left nz

private theorem residual (M : I → W →ₗ[K] Dual K Z) (one : RankOne M)
    (j : I) (u v : W) (x : Z) (ne : M j u x ≠ 0) (zero : M j v x = 0) :
    ∀ i, M i v = (M i u x / M j u x) • M j v := by
  intro i
  have zi : M i v x = 0 := by
    have h := one i j v u x
    rw [zero,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right ne
  apply LinearMap.ext
  intro y
  rw [LinearMap.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff ne]
  have h := one i j v u (x+y)
  rw [map_add,map_add,map_add,map_add,zi,zero,zero_add,zero_add] at h
  linear_combination h - one i j v u y

theorem constant_column (M : I → W →ₗ[K] Dual K Z) (one : RankOne M)
    (rich : ∀ f : Dual K W, ∃ v, f v = 0 ∧ ∃ i z, M i v z ≠ 0) :
    ∃ (c : I → K) (j : I), c j = 1 ∧ ∀ i, M i = c i • M j := by
  obtain ⟨u,_,j,x,ne⟩ := rich 0
  obtain ⟨v,zv,k,z,hk⟩ := rich ((M j).flip x)
  let c := fun i => M i u x / M j u x
  have eq (i) : M i v = c i • M j v := residual M one j u v x ne zv i
  have hz : M j v z ≠ 0 := by
    intro bad
    rw [eq,LinearMap.smul_apply,bad,smul_zero] at hk
    exact hk rfl
  refine ⟨c,j,div_self ne,fun i => ?_⟩
  apply LinearMap.ext
  intro w
  change M i w = c i • M j w
  apply sub_eq_zero.mp
  apply product_zero (M j v) _ _ z hz
  intro y
  have h := one i j v w y
  rw [eq,LinearMap.smul_apply,smul_eq_mul] at h
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination -h

theorem scalar_kernel [FiniteDimensional K W] (dim : finrank K W = 4) (f : Dual K W) :
    3 ≤ finrank K (LinearMap.ker f) := by
  have eq := f.finrank_range_add_finrank_ker
  have le := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_self] at le
  omega

end Abstract

attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
  [FiniteDimensional (FieldAt n) W]
  {A B : Finset (Fin n)}

abbrev DualCol (n : ℕ) := Dual (FieldAt n) (Col n)

/-- The diagonal, overlap, rank and extension properties of the stack.
Here Q is twice the quadratic, written as a symmetric bilinear form.
The final condition only asserts that an augmentation solving its tests
represents a motion extending to the one-center deletion. -/
structure StackHyp (A B : Finset (Fin n)) (x : Col n)
    (Q : W →ₗ[FieldAt n] Form n) (M : B → W →ₗ[FieldAt n] DualCol n) : Prop where
  four : A.card = 4
  five : B.card = 5
  dim : finrank (FieldAt n) W = 4
  sym : ∀ w u v, Q w u v = Q w v u
  diag : ∀ w i, i ∈ A → Q w (P i) (P i) = 0
  extra : ∀ w (b : B), Q w (P b.val) (P b.val) = 2 * M b w (P b.val)
  agree : ∀ w (b : B), b.val ∈ A → ∀ z, Q w (P b.val) z = M b w z
  joint : ∀ w, Q w = 0 → (∀ b, M b w = 0) → w = 0
  quadrics : 3 ≤ finrank (FieldAt n) (LinearMap.range Q)
  extend : ∃ E : Submodule (FieldAt n) W, finrank (FieldAt n) E = 2 ∧
    ∀ w (z : DualCol n), (∀ b : B, M b w x = z (P b.val)) → Q w x x = 2 * z x → w ∈ E

namespace StackHyp
variable {x : Col n} {Q : W →ₗ[FieldAt n] Form n}
    {M : B → W →ₗ[FieldAt n] DualCol n} (g : StackHyp A B x Q M)
include g

omit [FiniteDimensional (FieldAt n) W] in
theorem kernel (L : Submodule (FieldAt n) W) (zero : ∀ w ∈ L, ∀ b, M b w = 0) :
    finrank (FieldAt n) L ≤
      Spokes.Shared.capacity (A ∩ B).card - (9 - 2*(A ∩ B).card) := by
  let U := Q.comp L.subtype
  have inj : Function.Injective U := by
    intro u v eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply g.joint
    · rw [map_sub]
      exact sub_eq_zero.mpr eq
    · exact zero _ (L.sub_mem u.property v.property)
  have h := projected_bound A (A ∩ B) (B \ A) g.four inter_subset_left
    disjoint_sdiff_self_right (LinearMap.range U)
    (by rintro _ ⟨w,rfl⟩; exact g.sym w)
    (by rintro _ ⟨w,rfl⟩; exact g.diag w) (by
      rintro _ ⟨w,rfl⟩ i hi
      let b : B := ⟨i,(mem_sdiff.mp hi).1⟩
      change Q w.val (P b.val) (P b.val) = _
      rw [g.extra,zero _ w.property,LinearMap.zero_apply,mul_zero]) (by
      rintro _ ⟨w,rfl⟩ i hi z
      let b : B := ⟨i,(mem_inter.mp hi).2⟩
      change Q w.val (P b.val) z = _
      rw [g.agree w.val b (mem_inter.mp hi).1,zero _ w.property,LinearMap.zero_apply])
  rw [LinearMap.finrank_range_of_inj inj] at h
  have overlap := card_le_card (inter_subset_left (s₁:=A) (s₂:=B))
  have card := card_sdiff_add_card_inter B A
  rw [inter_comm,g.five] at card
  rw [g.four] at overlap
  have e : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 ∨ (A ∩ B).card = 2 ∨
      (A ∩ B).card = 3 ∨ (A ∩ B).card = 4 := by omega
  unfold Spokes.Shared.capacity
  rcases e with he|he|he|he|he <;> rw [he] at card h ⊢ <;> omega

theorem factor (one : RankOne M) :
    ∃ (c : B → FieldAt n) (j : B), c j = 1 ∧ ∀ i, M i = c i • M j := by
  apply constant_column M one
  intro r
  by_contra! bad
  have bound := g.kernel (LinearMap.ker r) (fun w h b => LinearMap.ext (bad w h b))
  have sub : (A ∩ B).card ≤ 4 := g.four ▸ card_le_card inter_subset_left
  have := (Spokes.Shared.kernel_bound sub bound).1
  have := scalar_kernel g.dim r
  omega

end StackHyp

theorem independent_cols {A : Finset (Fin n)} (four : A.card = 4) (S : Finset (Fin n))
    (small : S.card ≤ 4) : LinearIndependent (FieldAt n) (fun i : S => P i.val) := by
  have big : 4 ≤ (univ : Finset (Fin n)).card := four ▸ card_le_card (subset_univ A)
  obtain ⟨U,su,_,cnt⟩ := exists_subsuperset_card_eq (subset_univ S) small big
  obtain ⟨e,he⟩ := Generic.fourBasis (show Fintype.card ↥U = 4 by simp [cnt])
    (fun i : U => i.val) Subtype.val_injective
  let f : S → U := fun i => ⟨i.val,su i.property⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun y : U => y.val) eq)
  have eq : (fun i : S => P i.val) = e ∘ f := funext fun i => (he (f i)).symm
  rw [eq]
  exact e.linearIndependent.comp _ inj

namespace StackHyp
variable {x : Col n} {Q : W →ₗ[FieldAt n] Form n}
    {M : B → W →ₗ[FieldAt n] DualCol n} (g : StackHyp A B x Q M)
include g

/-- Invertibility criterion. The multiplier column cannot be an
evaluation of a single linear form on the five columns. -/
theorem no_form {c : B → FieldAt n} {d : W →ₗ[FieldAt n] DualCol n}
    (eq : ∀ b, M b = c b • d) (z : DualCol n) (fit : ∀ b, z (P b.val) = c b) : False := by
  obtain ⟨E,two,restore⟩ := g.extend
  let f : Dual (FieldAt n) W :=
    { toFun := fun w => Q w x x - 2 * (d w x * z x)
      map_add' := by intro a b; simp [add_mul,mul_add]; ring
      map_smul' := by intro a b; simp; ring }
  have sub : LinearMap.ker f ≤ E := by
    intro w hw
    refine restore w (d w x • z) (fun b => ?_) ?_
    · simp [eq,fit,mul_comm]
    · exact sub_eq_zero.mp hw
  have a := scalar_kernel g.dim f
  have b := Submodule.finrank_mono sub
  omega

end StackHyp

/-- Extend arbitrary scalar data on at most four labels. -/
theorem four_eval {A : Finset (Fin n)} (four : A.card = 4) (S : Finset (Fin n))
    (small : S.card ≤ 4) (r : S → FieldAt n) :
    ∃ z : DualCol n, ∀ b : S, z (P b.val) = r b := by
  have big : 4 ≤ (univ : Finset (Fin n)).card := four ▸ card_le_card (subset_univ A)
  obtain ⟨U,su,_,cnt⟩ := exists_subsuperset_card_eq (subset_univ S) small big
  obtain ⟨e,he⟩ := Generic.fourBasis (show Fintype.card ↥U = 4 by simp [cnt])
    (fun i : U => i.val) Subtype.val_injective
  let f : S → U := fun i => ⟨i.val,su i.property⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun y : U => y.val) eq)
  let t := Function.extend f r 0
  refine ⟨e.constr (FieldAt n) t,fun b => ?_⟩
  change e.constr (FieldAt n) t (P (f b).val) = _
  rw [← he,e.constr_basis]
  exact inj.extend_apply _ _ _

theorem dual_dimension (n : ℕ) : finrank (FieldAt n) (DualCol n) = 4 := by
  rw [Subspace.dual_finrank_eq,Module.finrank_eq_card_basis (axes n)]
  decide

end Graver.Recipients

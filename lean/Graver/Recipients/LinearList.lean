import Graver.Recipients.TenTests

/-! The mixed tests force the normalized multiplier list to be the
restriction of a single covector, contrary to activity. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

open Spatial Isolated
variable {n : ℕ} {U : Finset (Fin (n+1))} {a : Fin (n+1)} {e f : Edge (n+1)}
  {c : Fin (n+1) → FieldAt (n+1)} {H : DualCol (n+1) →ₗ[FieldAt (n+1)] Form (n+1)}

theorem old_evaluation (a : Fin (n+1)) (E : Basis J (FieldAt (n+1)) (Col (n+1))) :
    OldD (renameField a) (evaluateD (n+1)) E E.dualBasis := by
  intro m
  refine ⟨fun i => if m = i then 1 else 0,fun i => ?_⟩
  change _ = E.dualBasis m (E i)
  by_cases eq : i = m <;> simp [eq,E.dualBasis_apply_self,Finsupp.single_apply,Ne.symm]

theorem old_transpose (eight : U.card = 8) (he : onSet U e) (hf : onSet U f) (ne : e ≠ f)
    (off : a ∉ U) (E : Basis J (FieldAt (n+1)) (Col (n+1)))
    (base : ∀ i, P i = lift E (bary (pos i)))
    (old : ∀ i ∈ U, c i ∈ Set.range (renameField a))
    (tests : ∀ D, (∀ x y, H D x y = H D y x) ∧
      (∀ i ∈ U, H D (P i) (P i) = mixed c D i i) ∧
      H D (P e.val.1) (P e.val.2) = mixed c D e.val.1 e.val.2 ∧
      H D (P f.val.1) (P f.val.2) = mixed c D f.val.1 f.val.2) :
    OldQ (renameField a) (transposeH H) E E.dualBasis := by
  intro m
  have coord (i) (hi : i ∈ U) : E.dualBasis m (P i) ∈ Set.range (renameField a) := by
    rw [base]
    simpa [lift,E.dualBasis_apply_self,Finsupp.single_apply] using
      bary_old (show i ≠ a from fun h => off (h ▸ hi)) m
  have entry (i j) (hi : i ∈ U) (hj : j ∈ U) :
      mixed c (E.dualBasis m) i j ∈ Set.range (renameField a) := by
    obtain ⟨u,hu⟩ := old i hi
    obtain ⟨v,hv⟩ := old j hj
    obtain ⟨w,hw⟩ := coord i hi
    obtain ⟨x,hx⟩ := coord j hj
    exact ⟨u*x+v*w,by rw [map_add,map_mul,map_mul,hu,hv,hw,hx]; rfl⟩
  obtain ⟨sym,diag,qe,qf⟩ := tests (E.dualBasis m)
  choose r hr using tests_old eight he hf ne off E base _ sym
    (by intro i hi; rw [diag _ hi]; exact entry _ _ hi hi)
    (by rw [qe]; exact entry _ _ he.1 he.2)
    (by rw [qf]; exact entry _ _ hf.1 hf.2)
  exact ⟨r,hr⟩

section Pencil

variable {S K M Z : Type} [Field S] [Field K] [CharZero K] [Algebra S K]
    [AddCommGroup M] [Module K M] [AddCommGroup Z] [Module K Z]

theorem pencil (E : Basis J K Z) (L : Basis J K M)
    (B : Z →ₗ[K] Z →ₗ[K] Rate K M) (D : Z →ₗ[K] Rate K M)
    (oldQ : OldQ (algebraMap S K) B E L) (oldD : OldD (algebraMap S K) D E L)
    (p : Fin 3 → K) (fresh : AlgebraicIndependent S p)
    (x : Z) (base : x = lift E (bary p)) (vanish : ∀ m, D x m = 0 → B x x m = 0)
    (sym : ∀ u v, B u v = B v u) (r t : Z) (m l : M)
    (rich : B r r m * B t t l ≠ B r r l * B t t m) (nz : D r m = 1) :
    ∃ h : Z →ₗ[K] K, ∀ z w, B z z w = h z * D z w + h z * D z w := by
  have wedge : WedgeZero B D := by
    apply freshWedge B D E L oldQ oldD p fresh
    rw [← base]
    intro u v
    have q := vanish (D x v • u - D x u • v) (by simp [mul_comm])
    simp only [map_sub,map_smul,smul_eq_mul] at q
    rw [mul_comm,mul_comm _ (D x u)]
    exact sub_eq_zero.mp q
  have dn : D ≠ 0 := fun eq => one_ne_zero
    (nz.symm.trans (DFunLike.congr_fun (DFunLike.congr_fun eq r) m))
  obtain ⟨h,hh⟩ := wedgeFactor B D sym ⟨r,t,m,l,rich⟩ wedge dn
  refine ⟨(2 : K)⁻¹ • h,fun z w => ?_⟩
  rw [LinearMap.smul_apply,smul_eq_mul]
  linear_combination hh z z w / 2

end Pencil

set_option maxHeartbeats 1700000 in
theorem test_list (eight : U.card = 8) (he : onSet U e) (hf : onSet U f) (ne : e ≠ f)
    (off : a ∉ U) (old : ∀ i ∈ U, c i ∈ Set.range (renameField a))
    (two : ∃ b ∈ U, ∃ j ∈ U, b ≠ j ∧ c b ≠ 0 ∧ c j ≠ 0)
    (complete : ∀ D : DualCol (n+1), D (P a) = 0 → ∃ q : Form (n+1),
      q (P a) (P a) = 0 ∧ (∀ x y, q x y = q y x) ∧
      (∀ i ∈ U, q (P i) (P i) = mixed c D i i) ∧
      q (P e.val.1) (P e.val.2) = mixed c D e.val.1 e.val.2 ∧
      q (P f.val.1) (P f.val.2) = mixed c D f.val.1 f.val.2) :
    ∃ L : DualCol (n+1), ∀ i ∈ U, L (P i) = c i := by
  obtain ⟨E,base⟩ := tetra_basis (n+1)
  obtain ⟨R,tests⟩ := interpolate_ten eight he hf ne E c
  have oldQ := old_transpose eight he hf ne off E base old tests
  have vanish : ∀ D : DualCol (n+1), D (P a) = 0 → R D (P a) (P a) = 0 := by
    intro D z
    obtain ⟨q,hq,s,t,u,v⟩ := complete D z
    obtain ⟨s',t',u',v'⟩ := tests D
    rw [unique_ten eight he hf ne (R D) q s' s
      (fun i hi => (t' i hi).trans (t i hi).symm) (u'.trans u.symm) (v'.trans v.symm)]
    exact hq
  have sy : ∀ x y, transposeH R x y = transposeH R y x := by
    intro x y
    ext D
    exact (tests D).1 x y
  obtain ⟨T,_,four⟩ := exists_subset_card_eq (s:=U) (n:=4) (by omega)
  obtain ⟨b,hb,j,hj,bj,cb,cj⟩ := two
  obtain ⟨m,hm⟩ := four_eval four {b,j} (by simp [bj])
    (fun i => if i.val = b then 1 else 0)
  obtain ⟨l,hl⟩ := four_eval four {b,j} (by simp [bj])
    (fun i => if i.val = j then 1 else 0)
  have mb : m (P b) = 1 := by simpa using hm ⟨b,by simp⟩
  have mj : m (P j) = 0 := by simpa [bj.symm] using hm ⟨j,by simp⟩
  have lb : l (P b) = 0 := by simpa [bj] using hl ⟨b,by simp⟩
  have lj : l (P j) = 1 := by simpa using hl ⟨j,by simp⟩
  have rich : R m (P b) (P b) * R l (P j) (P j) ≠ R l (P b) (P b) * R m (P j) (P j) := by
    rw [(tests m).2.1 _ hb,(tests l).2.1 _ hj,(tests l).2.1 _ hb,(tests m).2.1 _ hj]
    simp [mixed,mb,lj,lb,mj,← two_mul,cb,cj]
  letI := (renameField a).toAlgebra
  obtain ⟨L,hL⟩ := pencil (S:=FieldAt n) (K:=FieldAt (n+1)) (M:=DualCol (n+1))
    (Z:=Col (n+1)) E E.dualBasis (transposeH R) (evaluateD (n+1)) oldQ (old_evaluation a E)
    (pos a) (Generic.independent a) (P a) (base a) vanish sy (P b) (P j) m l rich mb
  refine ⟨L,fun i hi => ?_⟩
  obtain ⟨D,hD⟩ := four_eval four {i} (by simp) (fun _ => 1)
  have one : D (P i) = 1 := hD ⟨i,by simp⟩
  have test := hL (P i) D
  change R D (P i) (P i) = L (P i) * D (P i) + L (P i) * D (P i) at test
  rw [(tests D).2.1 _ hi,mixed,one] at test
  linear_combination -test/2

end Graver.Recipients

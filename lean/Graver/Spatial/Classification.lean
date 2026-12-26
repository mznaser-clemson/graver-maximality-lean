import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The spatial five-spoke classification

The rates are linear functionals on motions. We normalize the symmetric
bilinear form so that B(z,z) = 2 Q(z). One can take L(z) = B(z,δ).
The proof of divisibility uses evaluations, without a polynomial UFD.
-/

namespace Graver.Spatial

variable {K M Z : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup Z] [Module K Z]

abbrev Rate (K M : Type*) [Field K] [AddCommGroup M] [Module K M] := M →ₗ[K] K

/-- Noncollinearity of two entries of the quadratic row. -/
def TwoDirections (B : Z →ₗ[K] Z →ₗ[K] Rate K M) : Prop :=
  ∃ x y : Z, ∃ m n : M, B x x m * B y y n ≠ B x x n * B y y m

/-- The two compatibility tests are dependent for all barycentric lifts. -/
def WedgeZero (B : Z →ₗ[K] Z →ₗ[K] Rate K M) (L : Z →ₗ[K] Rate K M) : Prop :=
  ∀ (z : Z) (m n : M), B z z m * L z n = B z z n * L z m

/-- Scalar interpolation identity obtained by taking the wedge at
z+e, z-e, z and e. The normalization is L(e)(m) = 1. -/
private lemma fourTests (a b c p q r s t u : K)
    (hp : (r + p + (p + t)) * (b + c) = (s + q + (q + u)) * (a + 1))
    (hm : (r - p - (p - t)) * (b - c) = (s - q - (q - u)) * (a - 1))
    (hz : r * b = s * a) (he : t * c = u * 1) :
    c * (r - (2*p - t*a) * a) + (2*p - t*a) * b = s := by
  linear_combination ((1-a)/2) * hp - ((1+a)/2) * hm + a * hz + (a^2-1) * he

/-- Factorization in the nonzero-derivative case, also excluding a
rank-one derivative. The argument works over any characteristic-zero field. -/
theorem wedgeFactor (B : Z →ₗ[K] Z →ₗ[K] Rate K M) (L : Z →ₗ[K] Rate K M)
    (symm : ∀ x y, B x y = B y x) (rankB : TwoDirections B)
    (wed : WedgeZero B L) (ne : L ≠ 0) :
    ∃ φ : Z →ₗ[K] K, ∀ (x y : Z) (n : M),
      2 * B x y n = φ x * L y n + φ y * L x n := by
  classical
  obtain ⟨e,m,em⟩ : ∃ (e : Z) (m : M), L e m = 1 := by
    obtain ⟨x,n,h⟩ : ∃ (x : Z) (n : M), L x n ≠ 0 := by
      by_contra h
      apply ne
      ext x n
      exact of_not_not (fun hn => h ⟨x,n,hn⟩)
    exact ⟨(L x n)⁻¹ • x, n, by simp [inv_mul_cancel₀ h, smul_eq_mul]⟩
  let φ : Z →ₗ[K] K := (2 : K) • (B e).flip m - (B e e m) • L.flip m
  have value (z : Z) : φ z = 2 * B e z m - B e e m * L z m := rfl
  have residual (z : Z) (n : M) :
      L e n * (B z z m - φ z * L z m) + φ z * L z n = B z z n := by
    have hp := wed (z + e) m n
    have hm := wed (z - e) m n
    have he := wed e m n
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, symm z e, em]
      at hp hm he
    rw [value]
    exact fourTests _ _ _ _ _ _ _ _ _ hp hm (wed z m n) he
  obtain ⟨v,n,hv⟩ : ∃ (v : Z) (n : M), L v n ≠ L e n * L v m := by
    by_contra h
    have prop (z : Z) (n : M) : B z z n = L e n * B z z m := by
      have hl : L z n = L e n * L z m := of_not_not (fun hh => h ⟨z,n,hh⟩)
      rw [← residual z n, hl]
      ring
    obtain ⟨x,y,i,j,ind⟩ := rankB
    apply ind
    rw [prop x i, prop x j, prop y i, prop y j]
    ring
  have away (z : Z) (hz : L z n ≠ L e n * L z m) :
      B z z m = φ z * L z m := by
    have H : (B z z m - φ z * L z m) * (L z n - L e n * L z m) = 0 := by
      have w := wed z m n
      rw [← residual z n] at w
      linear_combination w
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hz))
  have diag (z : Z) : B z z m = φ z * L z m := by
    by_cases hz : L z n = L e n * L z m
    · have hp := away (z + v) (by
        simp only [map_add, LinearMap.add_apply, hz, mul_add]
        exact fun h => hv (add_left_cancel h))
      have hm := away (z - v) (by
        simp only [map_sub, LinearMap.sub_apply, hz, mul_sub]
        exact fun h => hv (sub_right_inj.mp h))
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hp hm
      linear_combination hp / 2 + hm / 2 - away v hv
    · exact away z hz
  have allDiag (z : Z) (p : M) : B z z p = φ z * L z p := by
    have h := residual z p
    rw [diag] at h
    simpa using h.symm
  refine ⟨φ, fun x y p => ?_⟩
  have h := allDiag (x+y) p
  simp only [map_add, LinearMap.add_apply, symm y x] at h
  linear_combination h - allDiag x p - allDiag y p


/-- A concrete rank-two witness in the matrix of pair rates. -/
def IndependentEntries {I : Type*} (R : I → I → Rate K M) : Prop :=
  ∃ i j k l : I, ∃ m n : M, R i j m * R k l n ≠ R i j n * R k l m

/-- Polarization transfers rank two from mixed coefficients to diagonal rows. -/
theorem independentDiagonal {I : Type*} (A : I → Z)
    (B : Z →ₗ[K] Z →ₗ[K] Rate K M) (symm : ∀ x y, B x y = B y x)
    (ind : IndependentEntries (fun i j => B (A i) (A j))) : TwoDirections B := by
  classical
  by_contra bad
  obtain ⟨i,j,k,l,m,n,h⟩ := ind
  have he (x y : Z) : B x x m * B y y n = B x x n * B y y m :=
    of_not_not (fun hn => bad ⟨x,y,m,n,hn⟩)
  have h1 (x y z : Z) : B x y m * B z z n = B x y n * B z z m := by
    have h0 := he (x+y) z
    simp only [map_add, LinearMap.add_apply, symm y x] at h0
    linear_combination (h0 - he x z - he y z) / 2
  apply h
  have h0 := h1 (A i) (A j) (A k + A l)
  simp only [map_add, LinearMap.add_apply, symm (A l) (A k)] at h0
  linear_combination (h0 - h1 (A i) (A j) (A k) - h1 (A i) (A j) (A l)) / 2

private lemma independentDerivative {I : Type*}
    (R : I → I → Rate K M) (F : I → Rate K M) (f : I → K)
    (ind : IndependentEntries R)
    (polar : ∀ i j m, 2 * R i j m = f i * F j m + f j * F i m) :
    ∃ i j : I, ∃ m n : M, F i m * F j n ≠ F i n * F j m := by
  classical
  by_contra bad
  obtain ⟨i,j,k,l,m,n,h⟩ := ind
  have he (a b : I) : F a m * F b n = F a n * F b m :=
    of_not_not (fun hn => bad ⟨a,b,m,n,hn⟩)
  have h0 : (2 * R i j m) * (2 * R k l n) = (2 * R i j n) * (2 * R k l m) := by
    rw [polar,polar,polar,polar]
    linear_combination (f i*f k) * he j l + (f i*f l) * he j k +
      (f j*f k) * he i l + (f j*f l) * he i k
  apply h
  linear_combination h0 / 4

variable {I : Type*} [Fintype I]

omit [CharZero K] in
/-- A dependence with all coefficients nonzero needs at least three
nonzero entries if the family has two independent entries. -/
private lemma thirdEntry (F : I → Rate K M) (δ : I → K)
    (δne : ∀ i, δ i ≠ 0) (dep : ∀ m, ∑ i, δ i * F i m = 0)
    {i j : I} {m n : M} (h : F i m * F j n ≠ F i n * F j m) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ F k ≠ 0 := by
  classical
  by_contra bad
  have hdet : ∑ a, δ a * (F a m * F j n - F a n * F j m) = 0 := by
    simp_rw [mul_sub, ← mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, dep m, dep n]
    ring
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hdet
  · exact mul_ne_zero (δne i) (sub_ne_zero.mpr h) hdet
  · intro k _ hki
    by_cases hkj : k = j
    · rw [hkj]
      ring
    · have hz : F k = 0 := of_not_not (fun hne => bad ⟨k,hki,hkj,hne⟩)
      simp [hz]

/-- Exclusion of an implied clique on any four labels in a five-set. -/
def NoFour (R : I → I → Rate K M) : Prop :=
  ∀ k, ∃ i j, i ≠ k ∧ j ≠ k ∧ R i j ≠ 0

/-- An implied triangle complementary to a rigid pair, with proportional
cross rates at every anchor. -/
def Split (R : I → I → Rate K M) (F : I → Rate K M) : Prop :=
  ∃ k l : I, ∃ σ : K, k ≠ l ∧ σ ≠ 0 ∧ F k = 0 ∧ F l = 0 ∧ R k l = 0 ∧
    (∀ i j, i ≠ k → i ≠ l → j ≠ k → j ≠ l → R i j = 0) ∧
    (∀ i, i ≠ k → i ≠ l → R k i = σ • R l i)


/-- The two clique parts and the cross-rate proportionality follow
from the mixed coefficients and the count of five vertices. -/
theorem cliqueSplit (size : Fintype.card I = 5)
    (R : I → I → Rate K M) (F : I → Rate K M) (f δ : I → K)
    (ind : IndependentEntries R) (no4 : NoFour R)
    (diag : ∀ i, R i i = 0) (polar : ∀ i j m, 2 * R i j m = f i * F j m + f j * F i m)
    (δne : ∀ i, δ i ≠ 0) (dep : ∀ m, ∑ i, δ i * F i m = 0) :
    Split R F := by
  classical
  have off (i : I) (h : f i ≠ 0) : F i = 0 := by
    ext m
    have hi := polar i i m
    rw [diag, LinearMap.zero_apply] at hi
    change F i m = 0
    exact (mul_eq_zero.mp (show f i * F i m = 0 by linear_combination -hi / 2)).resolve_left h
  have fixed (i j : I) (hi : f i = 0) (hj : f j = 0) : R i j = 0 := by
    ext m
    have hij := polar i j m
    rw [hi,hj] at hij
    change R i j m = 0
    linear_combination hij / 2
  have outside (k : I) : ∃ i, f i ≠ 0 ∧ i ≠ k := by
    obtain ⟨i,j,hi,hj,hij⟩ := no4 k
    by_cases h : f i = 0
    · exact ⟨j,fun h' => hij (fixed i j h h'),hj⟩
    · exact ⟨i,h,hi⟩
  obtain ⟨a,b,m,n,hab⟩ := independentDerivative R F f ind polar
  obtain ⟨c,hca,hcb,hc⟩ := thirdEntry F δ δne dep hab
  have ha : F a ≠ 0 := by intro h; simp [h] at hab
  have hb : F b ≠ 0 := by intro h; simp [h] at hab
  have ab : a ≠ b := by intro h; subst b; exact hab (mul_comm _ _)
  obtain ⟨k,hk,_⟩ := outside a
  obtain ⟨l,hl,lk⟩ := outside k
  have disj (i j : I) (hi : F i ≠ 0) (hj : f j ≠ 0) : i ≠ j :=
    fun e => hi ((congrArg F e).trans (off j hj))
  have rest (i : I) (ik : i ≠ k) (il : i ≠ l) : f i = 0 := by
    by_contra h
    have hbound := Finset.card_le_univ ({i,c,a,b,l,k} : Finset I)
    simp [size,(disj a i ha h).symm,(disj b i hb h).symm,(disj c i hc h).symm,
      ik,il,hca,hcb,disj c k hc hk,disj c l hc hl,ab,disj a k ha hk,disj a l ha hl,
      disj b k hb hk,disj b l hb hl,lk] at hbound
  refine ⟨k,l,f k / f l,Ne.symm lk,div_ne_zero hk hl,off k hk,off l hl,?_,?_,?_⟩
  · ext x
    have h := polar k l x
    rw [off k hk,off l hl,LinearMap.zero_apply] at h
    change R k l x = 0
    linear_combination h / 2
  · exact fun i j ik il jk jl => fixed i j (rest i ik il) (rest j jk jl)
  · intro i ik il
    ext x
    change R k i x = (f k / f l) * R l i x
    rw [div_mul_eq_mul_div, eq_div_iff hl]
    have hk' := polar k i x
    have hl' := polar l i x
    rw [rest i ik il] at hk' hl'
    linear_combination (f l / 2) * hk' - (f k / 2) * hl'


variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Homogeneous position columns are covectors on augmented velocities.
Removing any one of the five gives a basis of the dual. -/
structure Frame (I K V : Type*) [Fintype I] [Field K] [AddCommGroup V] [Module K V] where
  size : Fintype.card I = 5
  P : I → Rate K V
  δ : I → K
  nz : ∀ i, δ i ≠ 0
  dep : ∑ i, δ i • P i = 0
  gen : ∀ k, ∃ b : Basis {i : I // i ≠ k} K (Rate K V), ∀ i, b i = P i.val

namespace Frame

variable (p : Frame I K V) (R : I → I → Rate K M) (v : I → M →ₗ[K] V)

/-- Augmented rates, with sign opposite to ordinary spatial rates. -/
def Represents : Prop :=
  ∀ i j m, R i j m = p.P i (v j m) + p.P j (v i m)

noncomputable def derivative (i : I) : Rate K M := ∑ j, p.δ j • R i j

omit [CharZero K] in
theorem separates (k : I) (y : V) (h : ∀ i, i ≠ k → p.P i y = 0) : y = 0 := by
  obtain ⟨b,hb⟩ := p.gen k
  have he : Module.Dual.eval K V y = 0 := by
    apply b.ext
    intro i
    rw [hb]
    exact h i.val i.property
  apply (Module.forall_dual_apply_eq_zero_iff K y).mp
  intro f
  exact DFunLike.congr_fun he f

omit [CharZero K] in
theorem derivative_apply (rep : p.Represents R v) (i : I) (m : M) :
    p.derivative R i m = p.P i (∑ j, p.δ j • v j m) := by
  unfold Represents at rep
  have hz : ∑ j, p.δ j * p.P j (v i m) = 0 := by
    have h := DFunLike.congr_fun p.dep (v i m)
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h
  simp only [derivative, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, rep,
    mul_add, Finset.sum_add_distrib, hz, add_zero, map_sum, map_smul]

omit [CharZero K] in
theorem derivative_dep (rep : p.Represents R v) (m : M) :
    ∑ i, p.δ i * p.derivative R i m = 0 := by
  simp_rw [p.derivative_apply R v rep]
  have h (y : V) : ∑ j, p.δ j * p.P j y = 0 := by
    simpa [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using
      DFunLike.congr_fun p.dep y
  exact h _

omit [CharZero K] in
theorem zeroDefect (rep : p.Represents R v) (k : I)
    (zero : ∀ i, p.derivative R i = 0) (m : M) : ∑ j, p.δ j • v j m = 0 := by
  apply p.separates k
  intro i _
  rw [← p.derivative_apply R v rep,zero,LinearMap.zero_apply]

omit [CharZero K] in
theorem interpolate (rep : p.Represents R v) (k : I)
    (zero : ∀ i, p.derivative R i = 0) (m : M) :
    ∃ T : Rate K V →ₗ[K] V, ∀ i, T (p.P i) = v i m := by
  classical
  obtain ⟨b,hb⟩ := p.gen k
  let T := b.constr K (fun i => v i.val m)
  have hrest (i : I) (hi : i ≠ k) : T (p.P i) = v i m := by
    rw [← hb ⟨i,hi⟩]
    exact b.constr_basis K (fun i => v i.val m) ⟨i,hi⟩
  refine ⟨T,fun i => ?_⟩
  by_cases hi : i = k
  · subst i
    have h : ∑ j, p.δ j • (T (p.P j) - v j m) = 0 := by
      simp_rw [smul_sub, ← map_smul T]
      rw [Finset.sum_sub_distrib, ← map_sum, p.dep, map_zero, p.zeroDefect R v rep k zero,
        sub_zero]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at h
    · exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (p.nz k))
    · intro j _ hj
      simp [hrest j hj]
  · exact hrest i hi

/-- The derivative of the quadratic in the direction δ equals the weighted
row sum. Its zero case gives interpolation, its nonzero case a split. -/
theorem dichotomy (A : I → Z) (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (symm : ∀ x y, B x y = B y x) (pair : ∀ i j, B (A i) (A j) = R i j)
    (rep : p.Represents R v) (rank : IndependentEntries R) (no4 : NoFour R)
    (diag : ∀ i, R i i = 0) (wed : WedgeZero B (B (∑ i, p.δ i • A i))) :
    (∀ i, p.derivative R i = 0) ∨ Split R (p.derivative R) := by
  classical
  let L := B (∑ i, p.δ i • A i)
  have hd (i : I) : L (A i) = p.derivative R i := by
    dsimp only [L]
    rw [symm, map_sum]
    simp only [map_smul,pair,derivative]
  by_cases hL : L = 0
  · left
    intro i
    rw [← hd,hL,LinearMap.zero_apply]
  right
  have hi : IndependentEntries (fun i j => B (A i) (A j)) := by
    simp only [pair]
    exact rank
  obtain ⟨φ,hφ⟩ := wedgeFactor B L symm (independentDiagonal A B symm hi) wed hL
  apply cliqueSplit p.size R (p.derivative R) (fun i => φ (A i)) p.δ rank no4 diag _
    p.nz (p.derivative_dep R v rep)
  intro i j m
  have h := hφ (A i) (A j) m
  rwa [pair,hd,hd] at h



/-- The other three labels are stationary after the implied triangle
has been pinned. -/
def Pinned (k l : I) : Prop := ∀ i, i ≠ k → i ≠ l → ∀ m, v i m = 0

omit [CharZero K] in
theorem pinnedSum (k l : I) (kl : k ≠ l) (pin : Pinned v k l) (m : M) :
    ∑ j, p.δ j • v j m = p.δ k • v k m + p.δ l • v l m := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  rw [Finset.sum_eq_single_of_mem l (by simp [kl.symm] : l ∈ Finset.univ.erase k)]
  intro i hi hil
  simp [pin i (Finset.mem_erase.mp hi).1 hil]

omit [CharZero K] in
theorem affineRatio (rep : p.Represents R v) (k l : I) (kl : k ≠ l)
    (pin : Pinned v k l) (zero : ∀ i, p.derivative R i = 0) :
    ∃ σ : K, σ ≠ 0 ∧ ∀ m, v k m = σ • v l m := by
  refine ⟨(p.δ k)⁻¹ * (-p.δ l), mul_ne_zero (inv_ne_zero (p.nz k)) (neg_ne_zero.mpr (p.nz l)), ?_⟩
  intro m
  have h := p.zeroDefect R v rep k zero m
  rw [p.pinnedSum v k l kl pin m] at h
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left h,inv_smul_smul₀ (p.nz k)]

omit [CharZero K] in
theorem ortho (rep : p.Represents R v) (self : ∀ i m, p.P i (v i m) = 0)
    (k l : I) (kl : k ≠ l) (pin : Pinned v k l) (fk : p.derivative R k = 0) (m : M) :
    p.P k (v l m) = 0 := by
  have h := p.derivative_apply R v rep k m
  rw [fk,LinearMap.zero_apply,p.pinnedSum v k l kl pin m,map_add,map_smul,map_smul,
    self,smul_zero,zero_add,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (p.nz l)

omit [CharZero K] in
theorem pivotRatio (rep : p.Represents R v) (self : ∀ i m, p.P i (v i m) = 0)
    (k l : I) (kl : k ≠ l) (pin : Pinned v k l)
    (fl : p.derivative R l = 0) (σ : K)
    (cross : ∀ i, i ≠ k → i ≠ l → R k i = σ • R l i) (m : M) :
    v k m = σ • v l m := by
  apply sub_eq_zero.mp
  apply p.separates k
  intro i ik
  rw [map_sub,map_smul]
  by_cases il : i = l
  · subst i
    have hl := p.ortho R v rep self l k kl.symm (fun j jl jk => pin j jk jl) fl m
    simp [hl,self]
  · have h := DFunLike.congr_fun (cross i ik il) m
    unfold Represents at rep
    rw [LinearMap.smul_apply,rep,rep,pin i ik il m,map_zero,map_zero,zero_add,zero_add] at h
    exact sub_eq_zero.mpr h


variable [FiniteDimensional K M]

omit [CharZero K] [Fintype I] in
/-- On a two-dimensional motion space, two independent rates jointly
detect all nonzero motions. -/
theorem detect (dim : Module.finrank K M = 2) (rank : IndependentEntries R)
    (m : M) (h : ∀ i j, R i j m = 0) : m = 0 := by
  obtain ⟨i,j,k,l,u,w,hdet⟩ := rank
  let a := R i j
  let b := R k l
  let d := a u * b w - a w * b u
  have nz : d ≠ 0 := sub_ne_zero.mpr hdet
  have eqdim : Module.finrank K M = Module.finrank K (K × K) := by
    simp [Module.finrank_prod, dim]
  have onto : Function.Surjective (a.prod b) := by
    rintro ⟨x,y⟩
    refine ⟨d⁻¹ • ((x*b w - y*a w) • u + (y*a u - x*b u) • w), ?_⟩
    apply Prod.ext
    · change a _ = x
      simp only [map_smul, map_add, smul_eq_mul]
      apply mul_left_cancel₀ nz
      rw [←mul_assoc, mul_inv_cancel₀ nz,one_mul]
      unfold d
      ring
    · change b _ = y
      simp only [map_smul, map_add, smul_eq_mul]
      apply mul_left_cancel₀ nz
      rw [←mul_assoc, mul_inv_cancel₀ nz,one_mul]
      unfold d
      ring
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mpr onto
  exact (LinearMap.ker_eq_bot'.mp (LinearMap.ker_eq_bot.mpr inj)) m (Prod.ext (h i j) (h k l))

omit [CharZero K] in
theorem moving (rep : p.Represents R v)
    (dim : Module.finrank K M = 2) (rank : IndependentEntries R)
    (k l : I) (pin : Pinned v k l) (σ : K) (ratio : ∀ m, v k m = σ • v l m)
    (m : M) (h : v l m = 0) : m = 0 := by
  have hv (i : I) : v i m = 0 := by
    by_cases ik : i = k
    · rw [ik,ratio,h,smul_zero]
    by_cases il : i = l
    · rw [il,h]
    exact pin i ik il m
  apply detect R dim rank m
  intro i j
  rw [rep,hv,hv,map_zero,map_zero,add_zero]

omit [CharZero K] in
private lemma twoAnchors (k l : I) (kl : k ≠ l) (size : Fintype.card I = 5) :
    ∃ x y z : I, ∀ i, i ≠ z → i = k ∨ i = l ∨ i = x ∨ i = y := by
  classical
  let U := (Finset.univ.erase k).erase l
  have hc : U.card = 3 := by
    unfold U
    rw [Finset.card_erase_of_mem (by simp [kl.symm] : l ∈ Finset.univ.erase k),
      Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,size]
  obtain ⟨x,y,z,_,_,_,hu⟩ := Finset.card_eq_three.mp hc
  refine ⟨x,y,z, fun i iz => ?_⟩
  by_cases ik : i = k
  · exact Or.inl ik
  by_cases il : i = l
  · exact Or.inr (Or.inl il)
  have hi : i ∈ U := by simp [U,ik,il]
  rw [hu] at hi
  exact Or.inr (Or.inr (by simpa [iz] using hi))

omit [CharZero K] in
/-- The image is the full plane in augmented coordinates, not merely
a subset of the plane. The two equations on y are the self equation at l
and orthogonality of its spatial component to the rod. -/
theorem plane (rep : p.Represents R v) (self : ∀ i m, p.P i (v i m) = 0)
    (dim : Module.finrank K M = 2) (rank : IndependentEntries R)
    (k l : I) (kl : k ≠ l) (pin : Pinned v k l) (fk : p.derivative R k = 0)
    (σ : K) (ratio : ∀ m, v k m = σ • v l m) (w y : V) :
    (∃ m, v k m = w ∧ v l m = y) ↔ w = σ • y ∧ p.P k y = 0 ∧ p.P l y = 0 := by
  constructor
  · rintro ⟨m,rfl,rfl⟩
    exact ⟨ratio m,p.ortho R v rep self k l kl pin fk m,self l m⟩
  rintro ⟨rfl,hk,hl⟩
  obtain ⟨a,b,c,hc⟩ := twoAnchors k l kl p.size
  have sep (t : V) (kt : p.P k t = 0) (lt : p.P l t = 0)
      (at' : p.P a t = 0) (bt : p.P b t = 0) : t = 0 := by
    apply p.separates c
    intro i ic
    rcases hc i ic with rfl | rfl | rfl | rfl
    · exact kt
    · exact lt
    · exact at'
    · exact bt
  let H := ((p.P a).comp (v l)).prod ((p.P b).comp (v l))
  have inj : Function.Injective H := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro m hm
    apply p.moving R v rep dim rank k l pin σ ratio m
    exact sep _ (p.ortho R v rep self k l kl pin fk m) (self l m)
      (congrArg Prod.fst hm) (congrArg Prod.snd hm)
  have eqdim : Module.finrank K M = Module.finrank K (K × K) := by
    simp [Module.finrank_prod,dim]
  obtain ⟨m,hm⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mp inj
    (p.P a y,p.P b y)
  have eq : v l m = y := by
    apply sub_eq_zero.mp
    apply sep
    · rw [map_sub,p.ortho R v rep self k l kl pin fk m,hk,sub_zero]
    · rw [map_sub,self l m,hl,sub_zero]
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst hm)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd hm)
  exact ⟨m,by rw [ratio m,eq],eq⟩



/-- The indicated pair is complementary to an implied triangle. -/
def Triangle (k l : I) : Prop :=
  k ≠ l ∧ ∀ i j, i ≠ k → i ≠ l → j ≠ k → j ≠ l → R i j = 0

/-- The center and any three old positions are independent. -/
def GenericCenter (C : Rate K V) : Prop :=
  ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
    ∀ y, C y = 0 → p.P a y = 0 → p.P b y = 0 → p.P c y = 0 → y = 0

omit [CharZero K] [FiniteDimensional K M] in
theorem fixedCenter (k l : I) (kl : k ≠ l) (pin : Pinned v k l)
    (C : Rate K V) (gen : p.GenericCenter C) (m : M) (u : V)
    (diag : C u = 0) (bars : ∀ i, C (v i m) + p.P i u = 0) : u = 0 := by
  classical
  let U := (Finset.univ.erase k).erase l
  have hc : U.card = 3 := by
    unfold U
    rw [Finset.card_erase_of_mem (by simp [kl.symm] : l ∈ Finset.univ.erase k),
      Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,p.size]
  obtain ⟨x,y,z,xy,xz,yz,hu⟩ := Finset.card_eq_three.mp hc
  have hz (i : I) (hi : i ∈ U) : p.P i u = 0 := by
    have hil := (Finset.mem_erase.mp hi).1
    have hik := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simpa [pin i hik hil m] using bars i
  exact gen x y z xy xz yz u diag (hz x (by simp [hu])) (hz y (by simp [hu]))
    (hz z (by simp [hu]))

omit [CharZero K] in
theorem topRates (rep : p.Represents R v) (self : ∀ i m, p.P i (v i m) = 0)
    (dim : Module.finrank K M = 2) (rank : IndependentEntries R)
    (k l : I) (kl : k ≠ l) (pin : Pinned v k l) (fk : p.derivative R k = 0)
    (σ : K) (nz : σ ≠ 0) (ratio : ∀ m, v k m = σ • v l m)
    (C : Rate K V) (gen : p.GenericCenter C) (m : M) (u : V)
    (diag : C u = 0) (bars : ∀ i, C (v i m) + p.P i u = 0)
    (nontrivial : ¬ (m = 0 ∧ u = 0)) :
    ∀ i, i ≠ k → i ≠ l → R k i m ≠ 0 ∧ R l i m ≠ 0 := by
  have center := p.fixedCenter v k l kl pin C gen m u diag bars
  have yne : v l m ≠ 0 := fun h =>
    nontrivial ⟨p.moving R v rep dim rank k l pin σ ratio m h,center⟩
  have hy : C (v l m) = 0 := by simpa [center] using bars l
  intro i ik il
  have nzrate : p.P i (v l m) ≠ 0 := fun h => yne (gen k l i kl ik.symm il.symm _ hy
    (p.ortho R v rep self k l kl pin fk m) (self l m) h)
  rw [rep,rep,pin i ik il m,ratio m,map_smul,map_zero,map_zero,zero_add,zero_add]
  exact ⟨mul_ne_zero nz nzrate,nzrate⟩

/-- Full pivot description in any representation pinning the selected
triangle. The scale is independent of the representative and motion.
When y is an augmented velocity, the equations P(k)y=P(l)y=0 express
the entire perpendicular plane in ordinary spatial coordinates. -/
def Pivot (k l : I) : Prop :=
  Triangle R k l ∧
    ∃ σ : K, σ ≠ 0 ∧ ∀ w : I → M →ₗ[K] V, p.Represents R w → Pinned w k l →
      ((∀ x y : V, (∃ m, w k m = x ∧ w l m = y) ↔
        x = σ • y ∧ p.P k y = 0 ∧ p.P l y = 0) ∧
      (∀ C : Rate K V, p.GenericCenter C → ∀ (m : M) (u : V), C u = 0 →
        (∀ i, C (w i m) + p.P i u = 0) → ¬ (m = 0 ∧ u = 0) →
        ∀ i, i ≠ k → i ≠ l → R k i m ≠ 0 ∧ R l i m ≠ 0))

/-- Algebraic five-spoke theorem. Inputs from the graph are the two-dimensional
motion space, rank and non-clique witnesses, and the compatibility identity
on the lifted center positions. The wedge factorization and clique split are
conclusions of the proof. In the triangle case the conclusion is read in
each frame in which the indicated triangle is pinned. -/
theorem classify (A : I → Z) (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (symm : ∀ x y, B x y = B y x) (pair : ∀ i j, B (A i) (A j) = R i j)
    (rep : p.Represents R v) (rank : IndependentEntries R) (no4 : NoFour R)
    (dim : Module.finrank K M = 2)
    (diag : ∀ i, R i i = 0) (wed : WedgeZero B (B (∑ i, p.δ i • A i))) :
    ((¬ ∃ k l, Triangle R k l) ∧ (∀ m, ∃ T : Rate K V →ₗ[K] V, ∀ i, T (p.P i) = v i m))
      ∨ ∃ k l, p.Pivot R k l := by
  classical
  have self (w : I → M →ₗ[K] V) (hw : p.Represents R w) (i : I) (m : M) :
      p.P i (w i m) = 0 := by
    have h := hw i i m
    rw [diag,LinearMap.zero_apply] at h
    linear_combination -h / 2
  have pivot (k l : I) (tri : Triangle R k l) (fk : p.derivative R k = 0)
      (σ : K) (nz : σ ≠ 0)
      (rat : ∀ w : I → M →ₗ[K] V, p.Represents R w → Pinned w k l →
        ∀ m, w k m = σ • w l m) : p.Pivot R k l := by
    refine ⟨tri,σ,nz,fun w hw pin => ?_⟩
    have eq := rat w hw pin
    exact ⟨p.plane R w hw (self w hw) dim rank k l tri.1 pin fk σ eq,
      p.topRates R w hw (self w hw) dim rank k l tri.1 pin fk σ nz eq⟩
  rcases p.dichotomy R v A B symm pair rep rank no4 diag wed with zero | split
  · by_cases ht : ∃ k l, Triangle R k l
    · obtain ⟨k,l,tri⟩ := ht
      refine Or.inr ⟨k,l,pivot k l tri (zero k) ((p.δ k)⁻¹ * (-p.δ l))
        (mul_ne_zero (inv_ne_zero (p.nz k)) (neg_ne_zero.mpr (p.nz l))) ?_⟩
      intro w hw pin m
      have h := p.zeroDefect R w hw k zero m
      rw [p.pinnedSum w k l tri.1 pin m] at h
      rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left h,inv_smul_smul₀ (p.nz k)]
    · obtain ⟨k,_⟩ := rank
      exact Or.inl ⟨ht,p.interpolate R v rep k zero⟩
  · obtain ⟨k,l,σ,kl,nz,fk,fl,_,tri,cross⟩ := split
    exact Or.inr ⟨k,l,pivot k l ⟨kl,tri⟩ fk σ nz
      (fun w hw pin => p.pivotRatio R w hw (self w hw) k l kl pin fl σ cross)⟩

variable [FiniteDimensional K V]

omit [CharZero K] [FiniteDimensional K M] in
/-- Prescribe the four projections off k, linearly in the motion. -/
private theorem prescribe (k : I) (q : I → Rate K M) :
    ∃ y : M →ₗ[K] V, ∀ i, i ≠ k → ∀ m, p.P i (y m) = q i m := by
  obtain ⟨b,hb⟩ := p.gen k
  let T : Rate K V →ₗ[K] Rate K M := b.constr K (fun i => q i.val)
  let y := (Module.evalEquiv K V).symm.toLinearMap.comp T.flip
  refine ⟨y,fun i ik m => ?_⟩
  have h : (Module.evalEquiv K V) (y m) = T.flip m :=
    (Module.evalEquiv K V).apply_symm_apply _
  have e := DFunLike.congr_fun h (p.P i)
  change p.P i (y m) = T (p.P i) m at e
  rw [e,← hb ⟨i,ik⟩]
  exact DFunLike.congr_fun (b.constr_basis K (fun j => q j.val) ⟨i,ik⟩) m

omit [CharZero K] [FiniteDimensional K M] in
/-- Construct pinned representatives. Prescribe the two mover velocities
using four projections each. The missing diagonal follows by the affine
relation on the five position columns. -/
theorem pinTriangle (rep : p.Represents R v)
    (diag : ∀ i, R i i = 0) (k l : I) (tri : Triangle R k l) :
    ∃ w : I → M →ₗ[K] V, p.Represents R w ∧ Pinned w k l := by
  classical
  have kl := tri.1
  have sym (i j : I) (m : M) : R i j m = R j i m := by
    rw [rep i j, rep j i, add_comm]
  obtain ⟨y,hy⟩ := p.prescribe k (fun i => R i l)
  let W : I → M →ₗ[K] V := fun i => if i = l then y else 0
  obtain ⟨x,hx⟩ := p.prescribe k (fun i => R i k - (p.P k).comp (W i))
  let w : I → M →ₗ[K] V := fun i => if i = k then x else W i
  have hp : Pinned w k l := by
    intro i ik il m
    simp [w,W,ik,il]
  have wk (i : I) (ik : i ≠ k) (m : M) :
      R i k m = p.P i (w k m) + p.P k (w i m) := by
    have hi := hx i ik m
    simp only [LinearMap.sub_apply,LinearMap.comp_apply] at hi
    simp [w,ik,hi]
  have wl (i : I) (ik : i ≠ k) (m : M) :
      R i l m = p.P i (w l m) + p.P l (w i m) := by
    have hl := hy l kl.symm m
    rw [diag,LinearMap.zero_apply] at hl
    by_cases il : i = l
    · subst i
      simp [w,W,kl.symm,hl,diag]
    · rw [hp i ik il m,map_zero,add_zero]
      simp [w,W,kl.symm,hy i ik m]
  let S : I → I → Rate K M := fun i j => (p.P i).comp (w j) + (p.P j).comp (w i)
  have Srep : p.Represents S w := fun _ _ _ => rfl
  have off (i : I) (ik : i ≠ k) (j : I) (m : M) : R i j m = S i j m := by
    rw [Srep]
    by_cases jk : j = k
    · subst j; exact wk i ik m
    by_cases jl : j = l
    · subst j; exact wl i ik m
    by_cases il : i = l
    · subst i
      rw [sym,wl j jk m,add_comm]
    · rw [tri.2 i j ik il jk jl,LinearMap.zero_apply,hp i ik il m,hp j jk jl m,
        map_zero,map_zero,add_zero]
  refine ⟨w,?_,hp⟩
  intro i j m
  change R i j m = S i j m
  by_cases ik : i = k
  · subst i
    by_cases jk : j = k
    · subst j
      have h : ∑ i, p.δ i * (p.derivative R i m - p.derivative S i m) = 0 := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib,p.derivative_dep R v rep,p.derivative_dep S w Srep,sub_zero]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at h
      · have h' := (mul_eq_zero.mp h).resolve_left (p.nz k)
        simp only [derivative,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at h'
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at h'
        · rw [← mul_sub] at h'
          exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (p.nz k))
        · intro j _ jk
          have hkj : R k j m = S k j m := by
            rw [sym,off j jk,Srep,Srep,add_comm]
          rw [hkj,sub_self]
      · intro i _ ik
        simp only [derivative,LinearMap.sum_apply,LinearMap.smul_apply,off i ik,sub_self,mul_zero]
    · rw [sym,off j jk,Srep,Srep,add_comm]
  · exact off i ik j m

end Frame


namespace Frame

variable (p : Frame I K V) (R : I → I → Rate K M) (v : I → M →ₗ[K] V)

omit [CharZero K] in
/-- Extend the rate matrix bilinearly in both indices. -/
theorem extendRates (rep : p.Represents R v) (A : Basis I K Z) :
    ∃ B : Z →ₗ[K] Z →ₗ[K] Rate K M, (∀ x y, B x y = B y x) ∧
      (∀ i j, B (A i) (A j) = R i j) := by
  classical
  let B : Z →ₗ[K] Z →ₗ[K] Rate K M := A.constr K (fun i => A.constr K (R i))
  have pair (i j : I) : B (A i) (A j) = R i j := by
    simp [B]
  have flip : B = B.flip := by
    apply A.ext
    intro i
    apply A.ext
    intro j
    change B (A i) (A j) = B (A j) (A i)
    rw [pair,pair]
    ext m
    rw [rep,rep,add_comm]
  exact ⟨B,fun x y => DFunLike.congr_fun (DFunLike.congr_fun flip x) y,pair⟩

omit [CharZero K] in
private theorem expand (A : I → Z) (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (pair : ∀ i j, B (A i) (A j) = R i j) (s t : I → K) (m : M) :
    B (∑ i, s i • A i) (∑ j, t j • A j) m =
      ∑ i, s i * ∑ j, t j * R i j m := by
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,pair,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [CharZero K] in
private theorem expandAt (A : I → Z) (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (pair : ∀ i j, B (A i) (A j) = R i j) (rep : p.Represents R v)
    (s t : I → K) (m : M) :
    B (∑ i, s i • A i) (∑ j, t j • A j) m =
      (∑ i, s i • p.P i) (∑ j, t j • v j m) +
      (∑ j, t j • p.P j) (∑ i, s i • v i m) := by
  rw [expand R A B pair]
  unfold Represents at rep
  simp only [rep, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [CharZero K] in
/-- An extending motion annihilates both compatibility tests. -/
theorem compatible (A : I → Z) (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (pair : ∀ i j, B (A i) (A j) = R i j) (rep : p.Represents R v)
    (s : I → K) (m : M) (u : V)
    (self : (∑ i, s i • p.P i) u = 0)
    (bars : ∀ i, (∑ j, s j • p.P j) (v i m) + p.P i u = 0) :
    B (∑ i, s i • A i) (∑ j, s j • A j) m = 0 ∧
      B (∑ i, p.δ i • A i) (∑ j, s j • A j) m = 0 := by
  have aux (t : I → K) (ht : (∑ i, t i • p.P i) u = 0) :
      (∑ i, s i • p.P i) (∑ i, t i • v i m) = 0 := by
    let C := ∑ i, s i • p.P i
    have h (i : I) : C (v i m) = -p.P i u := eq_neg_of_add_eq_zero_left (bars i)
    change C _ = 0
    simp only [map_sum,map_smul,h,smul_neg,Finset.sum_neg_distrib]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply] at ht
    rw [ht,neg_zero]
  have hδ : (∑ i, p.δ i • p.P i) u = 0 := by rw [p.dep,LinearMap.zero_apply]
  rw [expandAt p R v A B pair rep, expandAt p R v A B pair rep,
    p.dep, LinearMap.zero_apply,aux s self,aux p.δ hδ,add_zero]
  exact ⟨rfl,rfl⟩


open MvPolynomial

variable {S : Type*} [Field S] [Algebra S K]

omit [CharZero K] in
/-- Two rows of a determinant may be evaluated over the old coordinate
field even though the generic center coordinates live in a larger field. -/
private theorem transport (A : I → Z) (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (pair : ∀ i j, B (A i) (A j) = R i j)
    (m n : M) (s t : I → K)
    (gen : ∀ F G : MvPolynomial I S, aeval s F = aeval s G → aeval t F = aeval t G)
    (d : I → S) (hd : ∀ i, algebraMap S K (d i) = p.δ i)
    (a b : I → I → S)
    (ha : ∀ i j, algebraMap S K (a i j) = R i j m)
    (hb : ∀ i j, algebraMap S K (b i j) = R i j n)
    (h : B (∑ i, s i • A i) (∑ i, s i • A i) m * B (∑ i, p.δ i • A i) (∑ i, s i • A i) n =
      B (∑ i, s i • A i) (∑ i, s i • A i) n * B (∑ i, p.δ i • A i) (∑ i, s i • A i) m)
    :
    B (∑ i, t i • A i) (∑ i, t i • A i) m * B (∑ i, p.δ i • A i) (∑ i, t i • A i) n =
      B (∑ i, t i • A i) (∑ i, t i • A i) n * B (∑ i, p.δ i • A i) (∑ i, t i • A i) m := by
  let Q (r : I → I → S) : MvPolynomial I S :=
    ∑ i, X i * ∑ j, X j * C (r i j)
  let D (r : I → I → S) : MvPolynomial I S :=
    ∑ i, C (d i) * ∑ j, X j * C (r i j)
  have poly : aeval t (Q a * D b) = aeval t (Q b * D a) := by
    apply gen
    simp only [expand R A B pair] at h
    simpa only [Q,D,map_sum,map_mul,aeval_X,aeval_C,hd,ha,hb] using h
  simp only [expand R A B pair]
  simpa only [Q,D,map_sum,map_mul,aeval_X,aeval_C,hd,ha,hb] using poly

variable [FiniteDimensional K M]

omit [CharZero K] [Fintype I] in
private theorem commonKernel (dim : Module.finrank K M = 2) (a b : Rate K M)
    (w : M) (nw : w ≠ 0) (ha : a w = 0) (hb : b w = 0) (m n : M) :
    a m * b n = a n * b m := by
  by_contra ne
  let r : Bool → Bool → Rate K M := fun i _ => if i then a else b
  apply nw
  apply detect r dim ⟨true,true,false,false,m,n,ne⟩
  intro i _
  cases i
  · exact hb
  · exact ha

omit [CharZero K] [Fintype I] in
private theorem extendDet (dim : Module.finrank K M = 2) (a b c d : Rate K M)
    (m n : M) (rank : c m * d n ≠ c n * d m) (det : a m * b n = a n * b m)
    (x y : M) : a x * b y = a y * b x := by
  have nz : m ≠ 0 := by
    intro e
    apply rank
    simp [e]
  have aux (f : Rate K M) (fm : f m ≠ 0) : f m • n - f n • m ≠ 0 := by
    intro h
    have h1 := congrArg c h
    have h2 := congrArg d h
    simp only [map_sub,map_smul,map_zero,smul_eq_mul] at h1 h2
    apply rank
    apply mul_left_cancel₀ fm
    linear_combination c m * h2 - d m * h1
  by_cases am : a m = 0
  · by_cases bm : b m = 0
    · exact commonKernel dim a b m nz am bm x y
    apply commonKernel dim a b _ (aux b bm)
    · simp only [map_sub,map_smul,smul_eq_mul]
      linear_combination -det
    · simp [mul_comm]
  apply commonKernel dim a b _ (aux a am)
  · simp [mul_comm]
  · simp only [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr det


/-- A fresh center is given in homogeneous coordinates by sum s_i P_i.
These five parameters may vary freely, allowing both scaling and the
affine dependence of the old positions. The subfield S contains the old
rates on a chosen basis of motions and the old dependence coefficients.
An extension at this one generic center suffices. -/
theorem classifyAtGeneric [FiniteDimensional K V]
    (rep : p.Represents R v) (no4 : NoFour R) (dim : Module.finrank K M = 2)
    (diag : ∀ i, R i i = 0) (m n : M)
    (rank : ∃ i j k l, R i j m * R k l n ≠ R i j n * R k l m)
    (s : I → K) (gen : AlgebraicIndependent S s)
    (d : I → S) (hd : ∀ i, algebraMap S K (d i) = p.δ i)
    (a b : I → I → S)
    (ha : ∀ i j, algebraMap S K (a i j) = R i j m)
    (hb : ∀ i j, algebraMap S K (b i j) = R i j n)
    (w : M) (u : V) (nw : w ≠ 0)
    (self : (∑ i, s i • p.P i) u = 0)
    (bars : ∀ i, (∑ j, s j • p.P j) (v i w) + p.P i u = 0) :
    ((¬ ∃ k l, Triangle R k l) ∧ (∀ m, ∃ T : Rate K V →ₗ[K] V, ∀ i, T (p.P i) = v i m))
      ∨ ∃ k l, p.Pivot R k l ∧
        ∃ v' : I → M →ₗ[K] V, p.Represents R v' ∧ Pinned v' k l := by
  classical
  let A := Pi.basisFun K I
  obtain ⟨B,symm,pair⟩ := p.extendRates R v rep A
  obtain ⟨i,j,k,l,hn⟩ := rank
  have rk : IndependentEntries R := ⟨i,j,k,l,m,n,hn⟩
  have wed : WedgeZero B (B (∑ i, p.δ i • A i)) := by
    obtain ⟨hw,hw'⟩ := p.compatible R v A B pair rep s w u self bars
    have h := commonKernel dim _ _ w nw hw hw' m n
    intro z x y
    apply extendDet dim _ _ (R i j) (R k l) m n hn _ x y
    have h' := p.transport R A B pair m n s (fun i => A.repr z i)
      (fun _ _ e => congrArg _ (gen e)) d hd a b ha hb h
    rwa [A.sum_repr z] at h'
  rcases p.classify R v A B symm pair rep rk no4 dim diag wed with h | ⟨k,l,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨k,l,h,p.pinTriangle R v rep diag k l h.1⟩


omit [FiniteDimensional K M] in
/-- A change of representative alters center velocity by the same
infinitesimal rigid motion evaluated at the lifted position. -/
theorem transfer (rep : p.Represents R v)
    (v' : I → M →ₗ[K] V) (rep' : p.Represents R v')
    (s : I → K) (m : M) (u : V) (self : (∑ i, s i • p.P i) u = 0)
    (bars : ∀ i, (∑ j, s j • p.P j) (v i m) + p.P i u = 0) :
    ∃ u' : V, (∑ i, s i • p.P i) u' = 0 ∧
      ∀ i, (∑ j, s j • p.P j) (v' i m) + p.P i u' = 0 := by
  let C := ∑ i, s i • p.P i
  let h : I → V := fun i => v' i m - v i m
  let y := ∑ i, s i • h i
  have alt (i j : I) : p.P j (h i) = -p.P i (h j) := by
    simp only [h,map_sub]
    linear_combination rep i j m - rep' i j m
  have row (i : I) : C (h i) = -p.P i y := by
    simp only [C,y,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    simp_rw [alt i,smul_neg,Finset.sum_neg_distrib]
  have zero : C y = 0 := by
    have hy : C y = -C y := by
      calc
        C y = ∑ i, s i • C (h i) := by rw [show y = ∑ i, s i • h i from rfl, map_sum]; simp
        _ = -C y := by
          simp_rw [row,smul_neg,Finset.sum_neg_distrib]
          simp only [C,LinearMap.sum_apply,LinearMap.smul_apply]
    linear_combination hy / 2
  refine ⟨u+y,?_,fun i => ?_⟩
  · change C (u+y) = 0
    rw [map_add,zero,add_zero]
    exact self
  · have hi := row i
    simp only [h,map_sub] at hi
    rw [map_add]
    change C (v' i m) + _ = 0
    have bars_i := bars i
    change C (v i m) + p.P i u = 0 at bars_i
    linear_combination hi + bars_i


omit [FiniteDimensional K M] [CharZero K] in
private theorem genericByDet (s : I → K)
    (det : ∀ k l, k ≠ l → s k * p.δ l - s l * p.δ k ≠ 0) :
    p.GenericCenter (∑ i, s i • p.P i) := by
  classical
  intro a b c ab ac bc y hy ha hb hc
  let U := ((Finset.univ.erase a).erase b).erase c
  have card : U.card = 2 := by
    simp only [U]
    rw [Finset.card_erase_of_mem (by simp [ac.symm,bc.symm] :
      c ∈ (Finset.univ.erase a).erase b),
      Finset.card_erase_of_mem (by simp [ab.symm] : b ∈ Finset.univ.erase a),
      Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,p.size]
  obtain ⟨k,l,kl,e⟩ := Finset.card_eq_two.mp card
  have reduce (t : I → K) (h : (∑ i, t i • p.P i) y = 0) :
      t k * p.P k y + t l * p.P l y = 0 := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (by simp [ab.symm] : b ∈ Finset.univ.erase a),
      ← Finset.add_sum_erase _ _ (by simp [ac.symm,bc.symm] :
        c ∈ (Finset.univ.erase a).erase b)] at h
    unfold U at e
    simpa [e,ha,hb,hc,kl] using h
  have hdet := det k l kl
  have hk : p.P k y = 0 := by
    apply mul_left_cancel₀ hdet
    have hδ := reduce p.δ (by rw [p.dep,LinearMap.zero_apply])
    linear_combination p.δ l * reduce s hy - s l * hδ
  apply p.separates l
  intro i il
  by_cases ia : i = a
  · exact ia.symm ▸ ha
  by_cases ib : i = b
  · exact ib.symm ▸ hb
  by_cases ic : i = c
  · exact ic.symm ▸ hc
  have hi : i ∈ U := by simp [U,ia,ib,ic]
  rw [e] at hi
  have ik : i = k := by simpa [il] using hi
  exact ik.symm ▸ hk

omit [FiniteDimensional K M] [CharZero K] in
/-- Generic lifted positions avoid every plane through three old points. -/
theorem genericLift (s : I → K) (gen : AlgebraicIndependent S s)
    (d : I → S) (hd : ∀ i, algebraMap S K (d i) = p.δ i) :
    p.GenericCenter (∑ i, s i • p.P i) := by
  classical
  apply p.genericByDet
  intro k l kl
  apply sub_ne_zero.mpr
  intro bad
  have poly : X k * C (d l) = X l * C (d k) := by
    apply gen
    simpa [hd] using bad
  have test := congrArg (aeval (fun i => if i = k then (1:K) else 0) :
    MvPolynomial I S →ₐ[S] K) poly
  exact p.nz l (by simpa [kl.symm,hd] using test)


omit [CharZero K] [FiniteDimensional K M] in
/-- Two movers with all six cross entries nonzero determine the unique
implied triangle, up to ordering of the two complementary labels. -/
theorem uniqueTriangle (size : Fintype.card I = 5)
    (k l : I) (kl : k ≠ l) (m : M)
    (cross : ∀ i, i ≠ k → i ≠ l → R k i m ≠ 0 ∧ R l i m ≠ 0) :
    ∀ a b, Triangle R a b → (a = k ∧ b = l) ∨ (a = l ∧ b = k) := by
  classical
  intro a b tri
  have small : ({a,b,k,l} : Finset I).card < Fintype.card I := by
    rw [size]
    have h₁ := Finset.card_insert_le a ({b,k,l} : Finset I)
    have h₂ := Finset.card_insert_le b ({k,l} : Finset I)
    have h₃ := Finset.card_insert_le k ({l} : Finset I)
    simp only [Finset.card_singleton] at h₃
    omega
  have other : ∃ i, i ∉ ({a,b,k,l} : Finset I) := by
    by_contra! h
    have hsub : (Finset.univ : Finset I) ⊆ ({a,b,k,l} : Finset I) := fun i _ => h i
    exact (not_le_of_gt small) (by simpa using Finset.card_le_card hsub)
  obtain ⟨i,hi⟩ := other
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  obtain ⟨ia,ib,ik,il⟩ := hi
  have ka : k = a ∨ k = b := by
    apply or_iff_not_imp_left.mpr
    intro h1
    apply Classical.byContradiction
    intro h2
    apply (cross i ik il).1
    rw [tri.2 k i h1 h2 ia ib,LinearMap.zero_apply]
  have la : l = a ∨ l = b := by
    apply or_iff_not_imp_left.mpr
    intro h1
    apply Classical.byContradiction
    intro h2
    apply (cross i ik il).2
    rw [tri.2 l i h1 h2 ia ib,LinearMap.zero_apply]
  rcases ka with ka|kb <;> rcases la with la|lb
  · exact absurd (ka.trans la.symm) kl
  · exact Or.inl ⟨ka.symm,lb.symm⟩
  · exact Or.inr ⟨la.symm,kb.symm⟩
  · exact absurd (kb.trans lb.symm) kl

/-- Final spatial classification in augmented coordinates. In the pivot
case the fixed ratio and surjectivity in every pinned representative are
part of Pivot. An actual pinned representative is provided. The six
cross entries on the original representative's extending motions are
also nonzero, and the triangle is unique. -/
theorem classification [FiniteDimensional K V]
    (rep : p.Represents R v) (no4 : NoFour R) (dim : Module.finrank K M = 2)
    (diag : ∀ i, R i i = 0) (m n : M)
    (rank : ∃ i j k l, R i j m * R k l n ≠ R i j n * R k l m)
    (s : I → K) (gen : AlgebraicIndependent S s)
    (d : I → S) (hd : ∀ i, algebraMap S K (d i) = p.δ i)
    (a b : I → I → S)
    (ha : ∀ i j, algebraMap S K (a i j) = R i j m)
    (hb : ∀ i j, algebraMap S K (b i j) = R i j n)
    (w : M) (u : V) (nw : w ≠ 0)
    (self : (∑ i, s i • p.P i) u = 0)
    (bars : ∀ i, (∑ j, s j • p.P j) (v i w) + p.P i u = 0) :
    ((¬ ∃ k l, Triangle R k l) ∧ (∀ m, ∃ T : Rate K V →ₗ[K] V, ∀ i, T (p.P i) = v i m))
      ∨ ∃ k l, p.Pivot R k l ∧
        (∃ v' : I → M →ₗ[K] V, p.Represents R v' ∧ Pinned v' k l) ∧
        (∀ a b, Triangle R a b → (a = k ∧ b = l) ∨ (a = l ∧ b = k)) ∧
        (∀ (x : M) (y : V), x ≠ 0 → (∑ i, s i • p.P i) y = 0 →
          (∀ i, (∑ j, s j • p.P j) (v i x) + p.P i y = 0) →
          ∀ i, i ≠ k → i ≠ l → R k i x ≠ 0 ∧ R l i x ≠ 0) := by
  rcases p.classifyAtGeneric R v rep no4 dim diag m n rank s gen d hd a b ha hb w u nw self bars
    with h | ⟨k,l,h,v',rep',pin⟩
  · exact Or.inl h
  obtain ⟨σ,nz,hσ⟩ := h.2
  have cross (x : M) (y : V) (nx : x ≠ 0) (hy : (∑ i, s i • p.P i) y = 0)
      (hx : ∀ i, (∑ j, s j • p.P j) (v i x) + p.P i y = 0) :
      ∀ i, i ≠ k → i ≠ l → R k i x ≠ 0 ∧ R l i x ≠ 0 := by
    obtain ⟨y',hy',hx'⟩ := p.transfer R v rep v' rep' s x y hy hx
    exact (hσ v' rep' pin).2 _ (p.genericLift s gen d hd) x y' hy' hx' (fun he => nx he.1)
  exact Or.inr ⟨k,l,h,⟨v',rep',pin⟩,
    uniqueTriangle R p.size k l h.1.1 w (cross w u nw self bars),cross⟩

end Frame

namespace Frame

open MvPolynomial

variable {S : Type*} [Field S] [Algebra S K]
variable (p : Frame I K V) (R : I → I → Rate K M) (v : I → M →ₗ[K] V)

abbrev Axis := Option (Fin 3)

/-- Lift the standard homogeneous axes using old-field coefficients.
The axis none represents the origin, some j the j-th direction. -/
noncomputable def weights (c : Axis → I → S) (x : Fin 3 → K) (i : I) : K :=
  algebraMap S K (c none i) + ∑ j, x j * algebraMap S K (c (some j) i)

noncomputable def point (E : Basis Axis K (Rate K V)) (x : Fin 3 → K) : Rate K V :=
  E none + ∑ j, x j • E (some j)

noncomputable def project (z : I → K) : Rate K V := ∑ i, z i • p.P i

omit [CharZero K] in
private theorem projectSub (z t : I → K) : p.project (z-t) = p.project z - p.project t := by
  simp only [project,Pi.sub_apply,sub_eq_add_neg,add_smul,neg_smul,Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

omit [CharZero K] in
private theorem projectScale (α : K) (z : I → K) :
    p.project (α • z) = α • p.project z := by
  simp [project,Finset.smul_sum,mul_smul]

omit [CharZero K] in
private theorem projectPoint (E : Basis Axis K (Rate K V)) (c : Axis → I → S)
    (hc : ∀ j, (∑ i, algebraMap S K (c j i) • p.P i) = E j)
    (x : Fin 3 → K) : p.project (weights c x) = point E x := by
  unfold project weights point
  simp only [add_smul,Finset.sum_add_distrib,Finset.sum_smul,mul_smul,hc]
  rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := Fin 3))]
  simp_rw [← Finset.smul_sum,hc]

omit [CharZero K] in
/-- Every two lifts differ by a multiple of the known dependence. -/
private theorem kernelProject (z : I → K) (hz : p.project z = 0) :
    ∃ r : K, z = r • p.δ := by
  classical
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (by rw [p.size]; decide : 0 < Fintype.card I)
  let r := z k / p.δ k
  let w := z - r • p.δ
  have wk : w k = 0 := by simp [w,r,div_mul_cancel₀ _ (p.nz k)]
  have hw : p.project w = 0 := by
    rw [show w = z - r • p.δ from rfl,p.projectSub,p.projectScale,hz]
    simp [project,p.dep]
  obtain ⟨b,hb⟩ := p.gen k
  refine ⟨r,sub_eq_zero.mp ?_⟩
  change w = 0
  funext i
  by_cases ik : i = k
  · exact ik.symm ▸ wk
  let F := b.coord ⟨i,ik⟩
  have aux (j : I) : w j • F (p.P j) = if j = i then w i else 0 := by
    by_cases jk : j = k
    · subst j
      simp [wk,Ne.symm ik]
    rw [← hb ⟨j,jk⟩]
    by_cases ji : j = i
    · subst j; simp [F]
    · simp [F,ji,Ne.symm ji]
  have eq := congrArg F hw
  simp only [project,map_sum,map_smul,map_zero,aux] at eq
  simpa using eq


/-- Propagate an identity verified on the normalized three-dimensional
chart to arbitrary barycentric five-tuples, including the hyperplane at
infinity. The last hypothesis is a degree-at-most-three interpolation
rule along any affine line. -/
private theorem chartPropagation (E : Basis Axis K (Rate K V)) (c : Axis → I → S)
    (hc : ∀ j, (∑ i, algebraMap S K (c j i) • p.P i) = E j)
    (H : (I → K) → Prop) (chart : ∀ x : Fin 3 → K, H (weights c x))
    (scale : ∀ z (t : K), H z → H (t • z)) (shift : ∀ z (t : K), H z → H (z + t • p.δ))
    (interp : ∀ z v, H (z+v) → H (z-v) → H (z+v+v) → H (z-v-v) → H z) :
    ∀ z, H z := by
  classical
  let f := E.coord none
  have finite (z : I → K) (nz : f (p.project z) ≠ 0) : H z := by
    let α := f (p.project z)
    let x (j : Fin 3) := (E.repr (p.project z) (some j)) / α
    have h : p.project z = α • point E x := by
      have eq := E.sum_repr (p.project z)
      rw [Fintype.sum_option] at eq
      unfold point
      rw [smul_add,Finset.smul_sum]
      have hx (j : Fin 3) : α • x j • E (some j) =
          E.repr (p.project z) (some j) • E (some j) := by
        rw [smul_smul,mul_div_cancel₀ _ nz]
      simp_rw [hx]
      exact eq.symm
    have hz : p.project (z - α • weights c x) = 0 := by
      rw [p.projectSub,p.projectScale,p.projectPoint E c hc,h,sub_self]
    obtain ⟨r,hr⟩ := p.kernelProject _ hz
    rw [sub_eq_iff_eq_add.mp hr,add_comm]
    exact shift _ r (scale _ α (chart x))
  intro z
  by_cases hz : f (p.project z) = 0
  · let v := weights c (0 : Fin 3 → K)
    have hv : f (p.project v) = 1 := by
      unfold v
      rw [p.projectPoint E c hc]
      simp [point,f]
    have add (x y : I → K) : p.project (x+y) = p.project x + p.project y := by
      simp only [project,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    apply interp z v <;> apply finite <;>
      simp only [add,p.projectSub,map_add,map_sub,hz,hv] <;> norm_num
  · exact finite z hz


omit [CharZero K] [Fintype I] in
private theorem specialized (c : Axis → I → S) (x : Fin 3 → K)
    (gen : AlgebraicIndependent S x) (y : Fin 3 → K) (F G : MvPolynomial I S)
    (h : aeval (weights c x) F = aeval (weights c x) G) :
    aeval (weights c y) F = aeval (weights c y) G := by
  let U (i : I) : MvPolynomial (Fin 3) S :=
    C (c none i) + ∑ j, X j * C (c (some j) i)
  have eval (t : Fin 3 → K) (P : MvPolynomial I S) :
      aeval t (aeval U P) = aeval (weights c t) P := by
    have eq : (aeval t : MvPolynomial (Fin 3) S →ₐ[S] K).comp (aeval U) =
        aeval (weights c t) := by
      ext i
      simp [U,weights]
    exact DFunLike.congr_fun eq P
  rw [← eval y,← eval y]
  apply congrArg
  apply gen
  rwa [eval,eval]

theorem genericPoint (E : Basis Axis K (Rate K V)) (c : Axis → I → S)
    (hc : ∀ j, (∑ i, algebraMap S K (c j i) • p.P i) = E j)
    (x : Fin 3 → K) (gen : AlgebraicIndependent S x)
    (d : I → S) (hd : ∀ i, algebraMap S K (d i) = p.δ i) :
    p.GenericCenter (point E x) := by
  classical
  rw [← p.projectPoint E c hc]
  apply p.genericByDet
  intro k l kl
  apply sub_ne_zero.mpr
  intro bad
  let H := fun z : I → K => z k * p.δ l = z l * p.δ k
  have all : ∀ z, H z := by
    apply p.chartPropagation E c hc H
    · intro y
      have h := specialized c x gen y (X k * C (d l)) (X l * C (d k)) (by simpa [hd] using bad)
      simpa [H,hd] using h
    · intro z t h
      simp only [H,Pi.smul_apply,smul_eq_mul] at *
      linear_combination t * h
    · intro z t h
      simp only [H,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
      linear_combination h
    · intro z v hp hm _ _
      simp only [H,Pi.add_apply,Pi.sub_apply] at *
      linear_combination (hp + hm) / 2
  exact p.nz l (by simpa [H,Ne.symm kl] using all (fun i => if i = k then 1 else 0))


variable [FiniteDimensional K M]

set_option maxHeartbeats 1000000 in
/-- The center has only three fresh parameters. For the two tests, a
multiple of δ adds a multiple of the second row to the first. Rescaling
is homogeneous of total degree three. Four finite translates suffice to
recover the cubic identity on the exceptional hyperplane. -/
theorem wedgeAtPoint (E : Basis Axis K (Rate K V)) (c : Axis → I → S)
    (hc : ∀ j, (∑ i, algebraMap S K (c j i) • p.P i) = E j)
    (x : Fin 3 → K) (gen : AlgebraicIndependent S x)
    (rep : p.Represents R v) (dim : Module.finrank K M = 2) (m n : M)
    (rank : ∃ i j k l, R i j m * R k l n ≠ R i j n * R k l m)
    (d : I → S) (hd : ∀ i, algebraMap S K (d i) = p.δ i)
    (a b : I → I → S)
    (ha : ∀ i j, algebraMap S K (a i j) = R i j m)
    (hb : ∀ i j, algebraMap S K (b i j) = R i j n)
    (w : M) (u : V) (nw : w ≠ 0)
    (self : point E x u = 0) (bars : ∀ i, point E x (v i w) + p.P i u = 0)
    (B : (I → K) →ₗ[K] (I → K) →ₗ[K] Rate K M)
    (symm : ∀ x y, B x y = B y x)
    (pair : ∀ i j, B (Pi.basisFun K I i) (Pi.basisFun K I j) = R i j) :
    WedgeZero B (B p.δ) := by
  classical
  rw [← p.projectPoint E c hc] at self bars
  obtain ⟨hw,hw'⟩ := p.compatible R v _ B pair rep (weights c x) w u self bars
  have h := commonKernel dim _ _ w nw hw hw' m n
  have sum (z : I → K) : ∑ i, z i • Pi.basisFun K I i = z := by
    simpa using (Pi.basisFun K I).sum_repr z
  have dd (r : M) : B p.δ p.δ r = 0 := by
    have eq := p.expandAt R v _ B pair rep p.δ p.δ r
    simpa only [sum,p.dep,LinearMap.zero_apply,add_zero] using eq
  let H := fun z => B z z m * B p.δ z n = B z z n * B p.δ z m
  have all : ∀ z, H z := by
    apply p.chartPropagation E c hc H
    · intro y
      have ht := p.transport R _ B pair m n _ _ (specialized c x gen y) d hd a b ha hb h
      simpa only [sum] using ht
    · intro z t hz
      simp only [H,map_smul,LinearMap.smul_apply,smul_eq_mul] at hz ⊢
      linear_combination t^3 * hz
    · intro z t hz
      simp only [H,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        symm z p.δ,dd] at hz ⊢
      linear_combination hz
    · intro z r h1 h2 h3 h4
      simp only [H,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at h1 h2 h3 h4 ⊢
      linear_combination (4*h1 + 4*h2 - h3 - h4) / 6
  obtain ⟨i,j,k,l,hn⟩ := rank
  intro z r t
  exact extendDet dim _ _ (R i j) (R k l) m n hn (all z) r t


omit [CharZero K] [FiniteDimensional K M] in
/-- Inputs in the old field suffice to compute the four lift rows. The
fifth output coordinate pins one coefficient to zero. Invertibility over
the old field follows by using the frame dependence over K. -/
theorem oldAxes (E : Basis Axis K (Rate K V)) (r : I → Axis → S)
    (hr : ∀ i j, algebraMap S K (r i j) = E.coord j (p.P i)) :
    ∃ c : Axis → I → S, ∀ j, (∑ i, algebraMap S K (c j i) • p.P i) = E j := by
  classical
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (by rw [p.size]; decide : 0 < Fintype.card I)
  let T : (I → S) →ₗ[S] (Axis → S) × S := {
    toFun := fun z => (∑ i, z i • r i, z k)
    map_add' := by
      intro z t
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,Prod.mk_add_mk]
    map_smul' := by
      intro α z
      simp [Finset.smul_sum,mul_smul]
  }
  have act (z : I → S) (j : Axis) :
      E.coord j (p.project (fun i => algebraMap S K (z i))) = algebraMap S K ((T z).1 j) := by
    simp only [project,T,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_mul,hr]
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have zero : p.project (fun i => algebraMap S K (z i)) = 0 := by
      apply E.repr.injective
      ext j
      change E.coord j _ = E.coord j 0
      rw [act,hz,map_zero]
      exact map_zero (algebraMap S K)
    obtain ⟨t,ht⟩ := p.kernelProject _ zero
    have zk : z k = 0 := congrArg Prod.snd hz
    have tk := congrFun ht k
    simp only [Pi.smul_apply,smul_eq_mul,zk,map_zero] at tk
    have tz := (mul_eq_zero.mp tk.symm).resolve_right (p.nz k)
    funext i
    apply (algebraMap S K).injective
    simpa only [Pi.smul_apply,tz,zero_smul,Pi.zero_apply,map_zero] using congrFun ht i
  have dim : Module.finrank S (I → S) = Module.finrank S ((Axis → S) × S) := by
    simp [Module.finrank_prod,Axis,p.size]
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  choose f hf using onto
  refine ⟨fun j => f (Pi.single j 1,0),fun j => ?_⟩
  apply E.repr.injective
  ext l
  change E.coord l (p.project _) = E.coord l (E j)
  rw [act,hf]
  by_cases eq : j = l
  · subst j; simp
  · simp [eq,Ne.symm eq]


/-- Local classification using only three algebraically independent fresh
coordinates. The old positions are specified
by their four coordinates over S in the homogeneous coordinate basis E. -/
theorem classificationAtPoint [FiniteDimensional K V]
    (E : Basis Axis K (Rate K V)) (r : I → Axis → S)
    (hr : ∀ i j, algebraMap S K (r i j) = E.coord j (p.P i))
    (x : Fin 3 → K) (gen : AlgebraicIndependent S x)
    (rep : p.Represents R v) (no4 : NoFour R) (dim : Module.finrank K M = 2)
    (diag : ∀ i, R i i = 0) (m n : M)
    (rank : ∃ i j k l, R i j m * R k l n ≠ R i j n * R k l m)
    (d : I → S) (hd : ∀ i, algebraMap S K (d i) = p.δ i)
    (a b : I → I → S)
    (ha : ∀ i j, algebraMap S K (a i j) = R i j m)
    (hb : ∀ i j, algebraMap S K (b i j) = R i j n)
    (w : M) (u : V) (nw : w ≠ 0)
    (self : point E x u = 0) (bars : ∀ i, point E x (v i w) + p.P i u = 0) :
    ((¬ ∃ k l, Triangle R k l) ∧ (∀ m, ∃ T : Rate K V →ₗ[K] V, ∀ i, T (p.P i) = v i m))
      ∨ ∃ k l, p.Pivot R k l ∧
        (∃ v' : I → M →ₗ[K] V, p.Represents R v' ∧ Pinned v' k l) ∧
        (∀ a b, Triangle R a b → (a = k ∧ b = l) ∨ (a = l ∧ b = k)) ∧
        (∀ (q : M) (y : V), q ≠ 0 → point E x y = 0 →
          (∀ i, point E x (v i q) + p.P i y = 0) →
          ∀ i, i ≠ k → i ≠ l → R k i q ≠ 0 ∧ R l i q ≠ 0) := by
  classical
  obtain ⟨c,hc⟩ := p.oldAxes E r hr
  let A := Pi.basisFun K I
  obtain ⟨B,symm,pair⟩ := p.extendRates R v rep A
  have wedge := p.wedgeAtPoint R v E c hc x gen rep dim m n rank d hd a b ha hb
    w u nw self bars B symm pair
  have sum : ∑ i, p.δ i • A i = p.δ := by simpa [A] using A.sum_repr p.δ
  obtain ⟨i,j,k,l,hn⟩ := rank
  have rk : IndependentEntries R := ⟨i,j,k,l,m,n,hn⟩
  rcases p.classify R v A B symm pair rep rk no4 dim diag (by rwa [sum])
    with h | ⟨k,l,h⟩
  · exact Or.inl h
  obtain ⟨v',rep',pin⟩ := p.pinTriangle R v rep diag k l h.1
  obtain ⟨σ,nz,hσ⟩ := h.2
  have gp := p.genericPoint E c hc x gen d hd
  have cross (q : M) (y : V) (nq : q ≠ 0) (hy : point E x y = 0)
      (hq : ∀ i, point E x (v i q) + p.P i y = 0) :
      ∀ i, i ≠ k → i ≠ l → R k i q ≠ 0 ∧ R l i q ≠ 0 := by
    rw [← p.projectPoint E c hc] at hy hq gp
    obtain ⟨y',hy',hq'⟩ := p.transfer R v rep v' rep' (weights c x) q y hy hq
    exact (hσ v' rep' pin).2 _ gp q y' hy' hq' (fun he => nq he.1)
  exact Or.inr ⟨k,l,h,⟨v',rep',pin⟩,
    uniqueTriangle R p.size k l h.1.1 w (cross w u nw self bars),cross⟩

end Frame
end Graver.Spatial

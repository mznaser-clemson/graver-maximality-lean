import Graver.Deletion.Minors
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Localization.FractionRing

/-! # Affineness of the pivot ratio by two minor equations

The principal minors on two transverse test directions give
σ² Xᵢ² + σ P₃ + P₄ = 0, where the coefficients have the indicated
upper degree bounds. Coprimality removes the denominator, and the
degree comparison directly excludes higher terms.
-/

noncomputable section
namespace Graver.Mover
open MvPolynomial

abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 3) K

variable {K L : Type*} [Field K] [Field L]

theorem degree_mul {f g : Poly K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f*g).totalDegree = f.totalDegree + g.totalDegree := by
  rw [← degree_degLexDegree,MonomialOrder.degree_mul hf hg,
    Finsupp.degree_add,degree_degLexDegree,degree_degLexDegree]

theorem unit_of_degree_zero {f : Poly K} (hf : f ≠ 0) (h : f.totalDegree = 0) :
    IsUnit f := by
  have e := totalDegree_eq_zero_iff_eq_C.mp h
  have nz : coeff 0 f ≠ 0 := by
    intro eq
    exact hf (e.trans (by rw [eq,map_zero]))
  rw [e]
  exact IsUnit.map C (isUnit_iff_ne_zero.mpr nz)

theorem variables_prime (i j : Fin 3) (ne : i ≠ j) :
    IsRelPrime (X i : Poly K) (X j) := by
  intro d h k
  have nd : d ≠ 0 := by intro e; exact X_ne_zero i (zero_dvd_iff.mp (e ▸ h))
  obtain ⟨a,ha⟩ := h
  have na := right_ne_zero_of_mul ((ha.symm ▸ X_ne_zero i) : d*a ≠ 0)
  have deg := degree_mul nd na
  rw [← ha,totalDegree_X] at deg
  by_cases hd : d.totalDegree = 0
  · exact unit_of_degree_zero nd hd
  · have ua := unit_of_degree_zero na (by omega)
    have dvd : (X i : Poly K) ∣ X j := by
      rw [ha]
      obtain ⟨b,hb⟩ := (ua.dvd : a ∣ 1)
      exact dvd_trans ⟨b,by rw [mul_assoc,← hb,mul_one]⟩ k
    exact (ne (X_dvd_X.mp dvd)).elim

def Quadratic (f : Poly K →+* L) (s : L) (i : Fin 3) :=
  ∃ p q : Poly K, p.totalDegree ≤ 3 ∧ q.totalDegree ≤ 4 ∧
    s^2 * (f (X i))^2 + s * f p + f q = 0

variable {f : Poly K →+* L} {s : L}

theorem divisor (inj : Function.Injective f) {a b : Poly K}
    (cop : IsRelPrime a b) (eq : f a = s * f b)
    {i : Fin 3} (quadratic : Quadratic f s i) : b ∣ X i ^ 2 := by
  obtain ⟨p,q,_,_,h⟩ := quadratic
  apply (cop.symm.pow_right (n:=2)).dvd_of_dvd_mul_left
  refine ⟨-(a*p + b*q),inj ?_⟩
  simp only [map_mul,map_neg,map_add,map_pow,eq]
  linear_combination (f b)^2 * h

theorem polynomial (inj : Function.Injective f)
    (fraction : ∃ a b : Poly K, b ≠ 0 ∧ f a = s * f b)
    (u : Quadratic f s 0) (v : Quadratic f s 1) : ∃ r : Poly K, f r = s := by
  obtain ⟨a,b,nb,e⟩ := fraction
  obtain ⟨a',b',c,cop,rfl,rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' a b nb
  have nc : f c ≠ 0 := fun hz => left_ne_zero_of_mul nb (inj (hz.trans (map_zero f).symm))
  have eq : f a' = s * f b' := by
    apply mul_left_cancel₀ nc
    rw [← map_mul,e,map_mul,mul_left_comm]
  have prime : IsRelPrime (X (0 : Fin 3) ^ 2 : Poly K) (X 1 ^ 2) :=
    (variables_prime 0 1 (by decide)).pow
  have unit : IsUnit b' := prime (divisor inj cop eq u) (divisor inj cop eq v)
  obtain ⟨r,hr⟩ := (unit.dvd : b' ∣ 1)
  refine ⟨a'*r,?_⟩
  rw [map_mul,eq,mul_assoc,← map_mul,← hr,map_one,mul_one]

theorem affine_of_quadratic (inj : Function.Injective f)
    (fraction : ∃ a b : Poly K, b ≠ 0 ∧ f a = s * f b)
    (u : Quadratic f s 0) (v : Quadratic f s 1) :
    ∃ r : Poly K, r.totalDegree ≤ 1 ∧ f r = s := by
  obtain ⟨r,rfl⟩ := polynomial inj fraction u v
  refine ⟨r,?_,rfl⟩
  by_cases nr : r = 0
  · simp [nr]
  obtain ⟨p,q,hp,hq,h⟩ := u
  have eq : r*r*(X 0)^2 = -(r*p+q) := by
    apply inj
    simp only [map_mul,map_pow,map_neg,map_add]
    linear_combination h
  have hd := congrArg totalDegree eq
  rw [degree_mul (mul_ne_zero nr nr) (pow_ne_zero _ (X_ne_zero _)),
    degree_mul nr nr,totalDegree_X_pow,totalDegree_neg] at hd
  have b := totalDegree_add (r*p) q
  have c := totalDegree_mul r p
  omega

/-- The retained pinned velocities have coordinates y and at most one
extra scalar t. Subtracting three pairs of incident bar equations gives
this representation of the missing velocity at k. -/
structure Elimination (f : Poly K →+* L) (s : L) where
  U : Fin 3 → Fin 3 → Poly K
  A : Fin 3 → Poly K
  degree : ∀ i j, (U i j).totalDegree ≤ 1
  solves : ∀ y : Fin 3 → L, (∑ i, f (X i) * y i) = 0 →
    ∃ t : L, ∀ r, s * y r = (∑ j, f (U r j) * y j) + f (A r) * t

namespace Elimination
variable (E : Elimination f s)

def entry (i j l : Fin 3) := E.U l j * X i - E.U l i * X j

theorem entry_bound (i j l : Fin 3) : (E.entry i j l).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    exact Nat.add_le_add_right (E.degree _ _) 1
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    exact Nat.add_le_add_right (E.degree _ _) 1

theorem test (i j : Fin 3) (ne : i ≠ j) :
    ∃ t : L, ∀ r, s * (if r = j then f (X i) else if r = i then -f (X j) else 0) =
      f (E.entry i j r) + f (E.A r) * t := by
  let y : Fin 3 → L := fun r =>
    if r = j then f (X i) else if r = i then -f (X j) else 0
  have sum (a : Fin 3 → L) : (∑ r, a r * y r) = a j * f (X i) - a i * f (X j) := by
    have eq : ∀ r, a r * y r =
        (if r = j then a r * f (X i) else 0) -
        (if r = i then a r * f (X j) else 0) := by
      intro r
      by_cases h : r = j
      · subst r; simp [y,ne.symm]
      · by_cases hr : r = i <;> simp [y,h,hr,ne]
    simp [eq,Finset.sum_sub_distrib]
  obtain ⟨t,ht⟩ := E.solves y (by rw [sum,mul_comm,sub_self])
  refine ⟨t,fun r => ?_⟩
  change s * y r = _
  rw [ht,sum,entry,map_sub,map_mul,map_mul]

include E in
theorem quadratic (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Quadratic f s i := by
  obtain ⟨t,ht⟩ := E.test i j ij
  obtain ⟨u,hu⟩ := E.test i k ik
  have e₁ := ht j
  have e₂ := ht k
  have e₃ := hu j
  have e₄ := hu k
  simp only [ite_true,if_pos rfl,if_neg jk,if_neg jk.symm,if_neg ij.symm,
    if_neg ik.symm,mul_zero] at e₁ e₂ e₃ e₄
  refine ⟨-(X i * (E.entry i j j + E.entry i k k)),
    E.entry i j j * E.entry i k k - E.entry i k j * E.entry i j k,?_,?_,?_⟩
  · rw [totalDegree_neg]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    exact Nat.add_le_add_left ((totalDegree_add _ _).trans
      (max_le (E.entry_bound _ _ _) (E.entry_bound _ _ _))) 1
  · apply (totalDegree_sub _ _).trans
    exact max_le ((totalDegree_mul _ _).trans (Nat.add_le_add
      (E.entry_bound _ _ _) (E.entry_bound _ _ _)))
      ((totalDegree_mul _ _).trans (Nat.add_le_add (E.entry_bound _ _ _) (E.entry_bound _ _ _)))
  · simp only [map_neg,map_mul,map_add,map_sub]
    rw [show f (E.entry i j j) = s * f (X i) - f (E.A j) * t by linear_combination -e₁,
        show f (E.entry i j k) = -f (E.A k) * t by linear_combination -e₂,
        show f (E.entry i k j) = -f (E.A j) * u by linear_combination -e₃,
        show f (E.entry i k k) = s * f (X i) - f (E.A k) * u by linear_combination -e₄]
    ring

include E in
theorem rational : ∃ a b : Poly K, b ≠ 0 ∧ f a = s * f b := by
  by_cases n : E.A 0 = 0
  · obtain ⟨t,ht⟩ := E.test 1 0 (by decide)
    refine ⟨E.entry 1 0 0,X 1,X_ne_zero _,?_⟩
    simpa [n] using (ht 0).symm
  · obtain ⟨t,ht⟩ := E.test 2 1 (by decide)
    refine ⟨E.entry 2 1 1 * E.A 0 - E.entry 2 1 0 * E.A 1,
      X 2 * E.A 0,mul_ne_zero (X_ne_zero _) n,?_⟩
    have a := ht 1
    have b := ht 0
    simp at a b
    rw [map_sub,map_mul,map_mul,map_mul]
    linear_combination f (E.A 1) * b - f (E.A 0) * a

include E in
theorem affine (inj : Function.Injective f) : ∃ r : Poly K, r.totalDegree ≤ 1 ∧ f r = s :=
  affine_of_quadratic inj E.rational (E.quadratic 0 1 2 (by decide) (by decide) (by decide))
    (E.quadratic 1 0 2 (by decide) (by decide) (by decide))

end Elimination

theorem affine_coefficients {r : Poly K} (deg : r.totalDegree ≤ 1) :
    ∃ (β : K) (ψ : Fin 3 → K), r = C β - ∑ i, C (ψ i) * X i := by
  refine ⟨coeff 0 r,fun i => -(coeff (Finsupp.single i 1) r),?_⟩
  ext m
  rw [coeff_sub,coeff_C,coeff_sum]
  simp only [coeff_C_mul,coeff_X']
  by_cases h : m = 0
  · subst m
    simp
  by_cases k : ∃ j, Finsupp.single j (1 : ℕ) = m
  · obtain ⟨j,rfl⟩ := k
    simp [Ne.symm h,Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  push_neg at k
  have he : coeff m r = 0 := by
    by_contra neq
    have hm : m ∈ r.support := mem_support_iff.mpr neq
    have hd := (le_totalDegree hm).trans deg
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_three] at hd
    have a := k 0
    have b := k 1
    have c := k 2
    have alt : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = Finsupp.single 2 1 := by
      by_cases h₀ : m 0 = 1
      · right; left; ext i; fin_cases i <;> simp <;> omega
      by_cases h₁ : m 1 = 1
      · right; right; left; ext i; fin_cases i <;> simp <;> omega
      by_cases h₂ : m 2 = 1
      · right; right; right; ext i; fin_cases i <;> simp <;> omega
      left; ext i; fin_cases i <;> simp <;> omega
    exact alt.elim h fun e => e.elim a.symm fun d => d.elim b.symm c.symm
  simp [he,k,Ne.symm h]

theorem Elimination.form (E : Elimination f s) (inj : Function.Injective f) :
    ∃ (β : K) (ψ : Fin 3 → K), s = f (C β) - ∑ i, f (C (ψ i)) * f (X i) := by
  obtain ⟨r,d,rfl⟩ := E.affine inj
  obtain ⟨β,ψ,h⟩ := affine_coefficients d
  exact ⟨β,ψ,by rw [h,map_sub,map_sum]; simp⟩

end Graver.Mover

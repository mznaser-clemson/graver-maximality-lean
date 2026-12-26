import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-! # Coprime test minors in Proposition 6.1

A third linear row in the generic span of the two test rows is a
constant linear combination if their maximal minors have no common
nonunit divisor. The argument works for any number of columns.
-/
namespace Graver.Deletion.Minors
open MvPolynomial Matrix

variable {R σ ι : Type*}

def minor [CommRing R] (a b : ι → R) (i j : ι) : R :=
  a i * b j - a j * b i

/-- A homogeneous polynomial dividing another homogeneous polynomial
of the same degree already divides it with a constant quotient. -/
theorem homogeneous_quotient [CommRing R] {p q : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n) (hd : p ∣ q) :
    ∃ r : R, q = C r * p := by
  classical
  obtain ⟨u,hu⟩ := hd
  refine ⟨coeff 0 u, ?_⟩
  ext d
  rw [coeff_C_mul]
  by_cases he : d.degree = n
  · rw [hu,coeff_mul,Finset.sum_eq_single_of_mem (d,0) (by simp)]
    · exact mul_comm _ _
    rintro ⟨i,j⟩ hij hne
    have hi : i.degree ≠ n := by
      intro h
      have ha : i+j = d := Finset.mem_antidiagonal.mp hij
      have hj : j = 0 := (Finsupp.degree_eq_zero_iff _).mp (by
        rw [← ha,Finsupp.degree_add,h] at he
        omega)
      exact hne (by simp [hj] at ha; simp [ha,hj])
    simp [hp.coeff_eq_zero hi]
  · rw [hq.coeff_eq_zero he,hp.coeff_eq_zero he,mul_zero]

/-- A fraction simultaneously represented over each maximal minor has
unit reduced denominator if the minors are primitive. -/
theorem divides_numerator [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (d p : R) (hd : d ≠ 0) (m a : ι → ι → R)
    (hprim : ∀ r, (∀ i j, r ∣ m i j) → IsUnit r)
    (he : ∀ i j, p * m i j = d * a i j) : d ∣ p := by
  obtain ⟨u,v,c,hrel,rfl,rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' p d hd
  have hc : c ≠ 0 := left_ne_zero_of_mul hd
  have hv : IsUnit v := by
    apply hprim
    intro i j
    apply hrel.symm.dvd_of_dvd_mul_left
    exact ⟨a i j, mul_left_cancel₀ hc (by rw [← mul_assoc,← mul_assoc,he i j])⟩
  exact mul_dvd_mul_left _ hv.dvd

variable {K : Type*} [Field K]
abbrev Row (σ K ι : Type*) [Field K] := ι → MvPolynomial σ K

private theorem quad {a b : Row σ K ι}
    (ha : ∀ i, (a i).IsHomogeneous 1) (hb : ∀ i, (b i).IsHomogeneous 1)
    (i j : ι) : (minor a b i j).IsHomogeneous 2 :=
  ((ha i).mul (hb j)).sub ((ha j).mul (hb i))

/-- Vanishing of the 3-by-3 determinants implies the constant
factorization used in the coprime-minor case, one output row at a time. -/
theorem constant_combination (a b t : Row σ K ι)
    (ha : ∀ i, (a i).IsHomogeneous 1) (hb : ∀ i, (b i).IsHomogeneous 1)
    (ht : ∀ i, (t i).IsHomogeneous 1)
    (hpivot : ∃ i j, minor a b i j ≠ 0)
    (hprim : ∀ r, (∀ i j, r ∣ minor a b i j) → IsUnit r)
    (hdet : ∀ i j k,
      det ![![a i,a j,a k], ![b i,b j,b k], ![t i,t j,t k]] = 0) :
    ∃ w u : K, ∀ k, t k = C w * a k + C u * b k := by
  classical
  obtain ⟨i,j,hd⟩ := hpivot
  have hc : ∀ k, minor a b i j * t k =
      minor t b i j * a k + minor a t i j * b k := by
    intro k
    have h := hdet i j k
    simp [det_fin_three] at h
    unfold minor
    linear_combination h
  have hw : minor a b i j ∣ minor t b i j := by
    apply divides_numerator _ _ hd (minor a b) (minor t b) hprim
    intro x y
    unfold minor at *
    linear_combination b x * hc y - b y * hc x
  have hu : minor a b i j ∣ minor a t i j := by
    apply divides_numerator _ _ hd (minor a b) (minor a t) hprim
    intro x y
    unfold minor at *
    linear_combination a y * hc x - a x * hc y
  obtain ⟨w,hw'⟩ := homogeneous_quotient (quad ha hb i j) (quad ht hb i j) hw
  obtain ⟨u,hu'⟩ := homogeneous_quotient (quad ha hb i j) (quad ha ht i j) hu
  refine ⟨w,u,?_⟩
  intro k
  apply mul_left_cancel₀ hd
  rw [hc k,hw',hu']
  ring

end Graver.Deletion.Minors

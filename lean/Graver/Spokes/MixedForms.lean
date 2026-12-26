import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Algebraic obstructions in §§7–8. Genericity is used upstream
to turn motion equations into functional identities and to assert
independence of specified columns. -/

namespace Graver.Spokes.MixedForms

variable {K Z : Type*} [Field K] [CharZero K]
  [AddCommGroup Z] [Module K Z]

abbrev Form (K Z : Type*) [Field K] [AddCommGroup Z] [Module K Z] := Z →ₗ[K] K
abbrev Bi (K Z : Type*) [Field K] [AddCommGroup Z] [Module K Z] := Z →ₗ[K] Form K Z

omit [CharZero K] in
/-- If the rate vector at a pivot factors through a fixed pair of linear
forms, any second expression with varying ratio must vanish on their
common kernel. The determinant identity is assumed on all columns. -/
theorem same_kernel (a b c d : Form K Z)
    (ratio : ∀ z, a z * d z = b z * c z)
    (ind : ∃ u v, a u * b v ≠ a v * b u)
    {x : Z} (ha : a x = 0) (hb : b x = 0) :
    c x = 0 ∧ d x = 0 := by
  obtain ⟨u,v,h⟩ := ind
  have p (z : Z) : a z * d x = b z * c x := by
    have hz := ratio (x+z)
    simp only [map_add,ha,hb,zero_add] at hz
    linear_combination hz - ratio z
  have hd : (a u * b v - a v * b u) * d x = 0 := by
    linear_combination (b v) * p u - (b u) * p v
  have hc : (a u * b v - a v * b u) * c x = 0 := by
    linear_combination (a v) * p u - (a u) * p v
  exact ⟨(mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr h),
    (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr h)⟩

/-- Two quadrics Q,R satisfying A Q + B R = 0 with A,B independent
have the form B g,-A g. No unique factorization theorem is used.
At e the pair A,B has values 1,0. Evaluating on z ± e recovers g. -/
theorem linear_quadratic (A B : Form K Z) (Q R : Bi K Z)
    (symQ : ∀ x y, Q x y = Q y x) (symR : ∀ x y, R x y = R y x)
    (h : ∀ z, A z * Q z z + B z * R z z = 0)
    (ind : ∃ e v, A e = 1 ∧ B e = 0 ∧ B v ≠ 0) :
    ∃ g : Form K Z, ∀ z, Q z z = B z * g z ∧ R z z = -(A z * g z) := by
  obtain ⟨e,v,he,hbe,hv⟩ := ind
  let g : Form K Z := (R e e) • A - (2 : K) • R e
  have val (z : Z) : g z = R e e * A z - 2 * R e z := rfl
  have sq : Q e e = 0 := by simpa [he,hbe] using h e
  have factor (z : Z) : Q z z = B z * g z := by
    have hp := h (z+e)
    have hm := h (z-e)
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
      he,hbe,sq,symQ z e,symR z e] at hp hm
    rw [val]
    linear_combination ((1 - A z)/2) * hp - ((1 + A z)/2) * hm + A z * h z
  have away (z : Z) (hz : B z ≠ 0) : R z z = -(A z * g z) := by
    apply mul_left_cancel₀ hz
    have h' := h z
    rw [factor] at h'
    linear_combination h'
  refine ⟨g, fun z => ⟨factor z, ?_⟩⟩
  by_cases hz : B z = 0
  · have hp := away (z+v) (by simp [hz,hv])
    have hm := away (z-v) (by simp [hz,hv])
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at hp hm
    linear_combination hp / 2 + hm / 2 - away v hv
  · exact away z hz

/-- The four columns can be selected in B_j ∪ {j} outside the common
kernel of A,B. They span, so a linear factor vanishing on them is zero. -/
theorem affine_obstruction (A B : Form K Z) (Q R : Bi K Z)
    (symQ : ∀ x y, Q x y = Q y x) (symR : ∀ x y, R x y = R y x)
    (h : ∀ z, A z * Q z z + B z * R z z = 0)
    (ind : ∃ e v, A e = 1 ∧ B e = 0 ∧ B v ≠ 0)
    (P : Fin 4 → Z) (spans : Submodule.span K (Set.range P) = ⊤)
    (outside : ∀ i, A (P i) ≠ 0 ∨ B (P i) ≠ 0)
    (vanish : ∀ i, Q (P i) (P i) = 0 ∧ R (P i) (P i) = 0) :
    ∀ z, Q z z = 0 ∧ R z z = 0 := by
  obtain ⟨g,hg⟩ := linear_quadratic A B Q R symQ symR h ind
  have kill : Submodule.span K (Set.range P) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    obtain ⟨hq,hr⟩ := vanish i
    rw [(hg _).1] at hq
    rw [(hg _).2, neg_eq_zero] at hr
    rcases outside i with ha|hb
    · exact (mul_eq_zero.mp hr).resolve_left ha
    · exact (mul_eq_zero.mp hq).resolve_left hb
  rw [spans] at kill
  intro z
  have gz : g z = 0 := LinearMap.mem_ker.mp (kill Submodule.mem_top)
  simp [(hg z).1,(hg z).2,gz]

/-- In the rank-four argument in Proposition 8.3, Q D y y is zero
whenever D y = 0. The identities hold on all columns after the
polynomial argument. Choose η nonvanishing on the five labels
(e.g. the homogenizing coordinate) and a transverse D.
The prescribed values must be restrictions of a single linear form. -/
theorem diagonal_interpolation {ι : Type*} (P : ι → Z) (c : ι → K)
    (Q : Form K Z →ₗ[K] Bi K Z)
    (symm : ∀ D x y, Q D x y = Q D y x)
    (vanish : ∀ y D, D y = 0 → Q D y y = 0)
    (values : ∀ D i, Q D (P i) (P i) = c i * D (P i))
    (η D : Form K Z) (nonzero : ∀ i, η (P i) ≠ 0)
    (ind : ∃ e v, D e = 1 ∧ η e = 0 ∧ η v ≠ 0) :
    ∃ g : Form K Z, ∀ i, g (P i) = c i := by
  have wedge (z : Z) : D z * Q η z z + η z * (-Q D) z z = 0 := by
    have h := vanish z ((D z) • η - (η z) • D) (by
      simp [smul_eq_mul,mul_comm,sub_eq_zero])
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul] at h
    simpa [sub_eq_add_neg] using h
  obtain ⟨g,hg⟩ := linear_quadratic D η (Q η) (-Q D) (symm η)
    (by intro x y; simp [symm D x y]) wedge ind
  refine ⟨g, fun i => ?_⟩
  apply mul_left_cancel₀ (nonzero i)
  rw [← (hg _).1, values, mul_comm]

omit [CharZero K] in
/-- Twin stress argument. The nonzero fixed-center tests are c and d,
respectively. The two independent variations have already identified
families U,V of center evaluations detecting the two defects. -/
theorem twin_interpolation {M I J : Type*}
    (U V : M → Z) (a : I → Form K Z) (b : J → Form K Z)
    (detectU : ∀ z, (∀ i, a i z = 0) → z = 0)
    (detectV : ∀ z, (∀ j, b j z = 0) → z = 0)
    (c d : Form K Z) (cne : ∃ m, c (U m) ≠ 0) (dne : ∃ m, d (V m) ≠ 0)
    (base : ∀ x y, c (U x) * d (V y) = c (U y) * d (V x))
    (varyU : ∀ x y i, a i (U x) * d (V y) = a i (U y) * d (V x))
    (varyV : ∀ x y j, c (U x) * b j (V y) = c (U y) * b j (V x))
    (x : M) (restored : c (U x) = 0 ∨ d (V x) = 0) :
    U x = 0 ∧ V x = 0 := by
  obtain ⟨s,hs⟩ := cne
  obtain ⟨t,ht⟩ := dne
  obtain ⟨hc,hd⟩ : c (U x) = 0 ∧ d (V x) = 0 := by
    rcases restored with hc|hd
    · have p := base s x
      rw [hc,zero_mul] at p
      exact ⟨hc,(mul_eq_zero.mp p).resolve_left hs⟩
    · have p := base x t
      rw [hd,mul_zero] at p
      exact ⟨(mul_eq_zero.mp p).resolve_right ht,hd⟩
  constructor
  · apply detectU
    intro i
    have p := varyU x t i
    rw [hd,mul_zero] at p
    exact (mul_eq_zero.mp p).resolve_right ht
  · apply detectV
    intro j
    have p := varyV s x j
    rw [hc,zero_mul] at p
    exact (mul_eq_zero.mp p).resolve_left hs

end Graver.Spokes.MixedForms


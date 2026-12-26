import Graver.Deletion.Signed

/-! # A nonunit common divisor of the test minors

The divisor need not be given homogeneous. Its top component suffices.
A quadratic common factor would put all restored directions in a
fixed line. The remaining linear case supplies the alternating factor.
-/

namespace Graver.Divisor
open Matrix MvPolynomial Graver.Deletion Graver.Deletion.Common Graver.Deletion.Signed
variable {K σ ι : Type*} [Field K]

private theorem top_ne {p : MvPolynomial σ K} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d,hd,hdeg⟩ := p.support.exists_mem_eq_sup
    (Finsupp.support_nonempty_iff.mpr hp) Finsupp.degree
  have he : d.degree = p.totalDegree := hdeg.symm
  intro h
  have hh := congrArg (coeff d) h
  rw [coeff_homogeneousComponent,if_pos he,coeff_zero] at hh
  exact (mem_support_iff.mp hd) hh

/-- The highest possible homogeneous component of a product. -/
theorem top_product (p q : MvPolynomial σ K) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p*q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  classical
  ext d
  rw [coeff_homogeneousComponent,coeff_mul,coeff_mul]
  by_cases hd : d.degree = p.totalDegree + q.totalDegree
  · rw [if_pos hd]
    apply Finset.sum_congr rfl
    rintro ⟨x,y⟩ hxy
    have hsum : x+y = d := Finset.mem_antidiagonal.mp hxy
    rw [← hsum,Finsupp.degree_add] at hd
    simp only [coeff_homogeneousComponent]
    by_cases h₁ : coeff x p = 0
    · simp [h₁]
    by_cases h₂ : coeff y q = 0
    · simp [h₂]
    have hx : x.degree ≤ p.totalDegree := le_totalDegree (mem_support_iff.mpr h₁)
    have hy : y.degree ≤ q.totalDegree := le_totalDegree (mem_support_iff.mpr h₂)
    rw [if_pos (by omega),if_pos (by omega)]
  · rw [if_neg hd,← coeff_mul]
    exact (((homogeneousComponent_isHomogeneous _ p).mul
      (homogeneousComponent_isHomogeneous _ q)).coeff_eq_zero hd).symm

private theorem top_factor {p q : MvPolynomial σ K}
    (hh : (p*q).IsHomogeneous 2) (h : p*q ≠ 0) :
    p.totalDegree + q.totalDegree = 2 ∧ p*q =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  have hc := top_product p q
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hh)] at hc
  split at hc
  · exact ⟨by assumption,hc⟩
  · exact (mul_ne_zero (top_ne (left_ne_zero_of_mul h))
      (top_ne (right_ne_zero_of_mul h)) hc.symm).elim

/-- A common nonunit divisor of quadratics yields a homogeneous linear
or homogeneous quadratic common divisor over the original field. -/
theorem classify (m : ι → MvPolynomial σ K)
    (hm : ∀ i, (m i).IsHomogeneous 2) (hn : ∃ i, m i ≠ 0)
    (hcommon : ∃ p, ¬ IsUnit p ∧ ∀ i, p ∣ m i) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ (P.IsHomogeneous 1 ∨ P.IsHomogeneous 2) ∧
      ∀ i, P ∣ m i := by
  classical
  obtain ⟨j,hj⟩ := hn
  obtain ⟨p,hp,hdiv⟩ := hcommon
  obtain ⟨q,he⟩ := hdiv j
  have hq := hm j
  rw [he] at hj hq
  have hp' := left_ne_zero_of_mul hj
  have hdeg := (top_factor hq hj).1
  have hpos : p.totalDegree ≠ 0 := by
    intro h
    have hc := totalDegree_eq_zero_iff_eq_C.mp h
    have hz : coeff 0 p ≠ 0 := by
      intro hz
      rw [hz,map_zero] at hc
      exact hp' hc
    apply hp
    rw [hc]
    exact (isUnit_iff_ne_zero.mpr hz).map C
  refine ⟨homogeneousComponent p.totalDegree p,top_ne hp',?_,?_⟩
  · have hh := homogeneousComponent_isHomogeneous p.totalDegree p
    rcases (show p.totalDegree = 1 ∨ p.totalDegree = 2 by omega) with h|h
    · exact .inl (by simpa [h] using hh)
    · exact .inr (by simpa [h] using hh)
  · intro i
    by_cases hz : m i = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨r,hr⟩ := hdiv i
    have hh := hm i
    rw [hr] at hz hh ⊢
    exact ⟨_,(top_factor hh hz).2⟩

private theorem quadratics {a b : Row σ}
    (ha : ∀ i, (a i).IsHomogeneous 1) (hb : ∀ i, (b i).IsHomogeneous 1)
    (i j : Fin 3) : (Minors.minor a b i j).IsHomogeneous 2 :=
  ((ha i).mul (hb j)).sub ((ha j).mul (hb i))

private theorem scale_minors {a b : Row σ} (z : σ → ℝ) {w : Fin 3 → Fin 3 → ℝ} {u : ℝ}
    (he : ∀ i j, eval z (Minors.minor a b i j) = u * w i j) :
    evaluate a z ×₃ evaluate b z = u • (![w 1 2,w 2 0,w 0 1] : Three) := by
  simp only [Minors.minor,map_sub,map_mul] at he
  funext i
  fin_cases i <;> simp [cross_apply,evaluate,he]

/-- The quadratic common-factor case would make all the good kernel
representatives multiples of one constant vector. -/
theorem fixed_line {a b : Row σ} (ha : ∀ i, (a i).IsHomogeneous 1)
    (hb : ∀ i, (b i).IsHomogeneous 1)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous 2)
    (hdiv : ∀ i j, p ∣ Minors.minor a b i j)
    {G : (σ → ℝ) → Prop} {g : (σ → ℝ) → Three}
    (hind : ∀ z, G z → LinearIndependent ℝ ![evaluate a z,evaluate b z])
    (hker : ∀ z, G z → evaluate a z ⬝ᵥ g z = 0 ∧ evaluate b z ⬝ᵥ g z = 0)
    (hn : ∀ z, G z → g z ≠ 0) :
    ∃ w : Three, ∀ z, G z → g z ∈ Submodule.span ℝ {w} := by
  choose w hw using fun i j =>
    Minors.homogeneous_quotient hp (quadratics ha hb i j) (hdiv i j)
  refine ⟨![w 1 2,w 2 0,w 0 1],?_⟩
  intro z hz
  obtain ⟨e,f⟩ := hker z hz
  obtain ⟨r,_,hr⟩ := kernel_line _ _ _
    (crossProduct_ne_zero_iff_linearIndependent.mpr (hind z hz)) e f (hn z hz)
  have hs : ∀ i j, eval z (Minors.minor a b i j) = eval z p * w i j := by
    intro i j
    rw [hw,map_mul,eval_C,mul_comm]
  apply Submodule.mem_span_singleton.mpr
  exact ⟨r * eval z p, by rw [hr,scale_minors z hs,MulAction.mul_smul]⟩

private theorem linear_row {a : Row σ} (ha : ∀ i, (a i).IsHomogeneous 1) :
    ∃ A : (σ → ℝ) →ₗ[ℝ] Three, ∀ z, A z = evaluate a z := by
  choose L hL using fun i => linear_eval (a i) (ha i)
  exact ⟨LinearMap.pi L, fun z => funext fun i => hL i z⟩

/-- Keep the minor product identity as well as the good kernel lines.
This lets the smooth-chart proof construct its fields directly from
minor values, without differentiating a choice of polynomial divisors. -/
private theorem product_linear {a b : Row σ}
    (ha : ∀ i, (a i).IsHomogeneous 1) (hb : ∀ i, (b i).IsHomogeneous 1)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous 1)
    (hdiv : ∀ i j, p ∣ Minors.minor a b i j)
    {G : (σ → ℝ) → Prop} (hne : ∃ z, G z)
    (hind : ∀ z, G z → LinearIndependent ℝ ![evaluate a z,evaluate b z]) :
    ∃ (L : (σ → ℝ) →ₗ[ℝ] ℝ) (D : (σ → ℝ) →ₗ[ℝ] Three),
      ∀ z, evaluate a z ×₃ evaluate b z = L z • D z := by
  obtain ⟨A,hA⟩ := linear_row ha
  obtain ⟨C,hC⟩ := linear_row hb
  obtain ⟨L,hL⟩ := linear_eval p hp
  have hz : ∀ z, L z = 0 → A z ×₃ C z = 0 := by
    intro z h
    have hs : ∀ i j, eval z (Minors.minor a b i j) = (0:ℝ) * (0:ℝ) := by
      intro i j
      obtain ⟨u,hu⟩ := hdiv i j
      rw [hu,map_mul,← hL,h,zero_mul,zero_mul]
    rw [hA,hC,scale_minors z (w := fun _ _ => 0) hs,zero_smul]
  obtain ⟨z,hz'⟩ := hne
  have hl : L z ≠ 0 := by
    intro h
    apply crossProduct_ne_zero_iff_linearIndependent.mpr (hind z hz')
    rw [← hA,← hC]
    exact hz _ h
  obtain ⟨D,hD⟩ := factor_on_hyperplane A C L ⟨z,hl⟩ hz
  exact ⟨L,D,fun u => by rw [← hA,← hC,hD]⟩

/-- Rank at least three on the symmetrized restored interpolant excludes
the fixed-line case. A nonunit common divisor therefore forces a linear
quotient parameter, with no extra divisor-type hypothesis. -/
theorem restored (a b : Row σ)
    (ha : ∀ i, (a i).IsHomogeneous 1) (hb : ∀ i, (b i).IsHomogeneous 1)
    (hcommon : ∃ p, ¬ IsUnit p ∧ ∀ i j, p ∣ Minors.minor a b i j)
    (G : (σ → ℝ) → Prop) (g : (σ → ℝ) → Three) (hg : GoodParameters ℝ G)
    (hind : ∀ z, G z → LinearIndependent ℝ ![evaluate a z,evaluate b z])
    (hker : ∀ z, G z → evaluate a z ⬝ᵥ g z = 0 ∧ evaluate b z ⬝ᵥ g z = 0)
    (M : Three →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ)
    (hkill : ∀ z, G z → M (g z) z = 0)
    (hsym : ∀ z, G z → 3 ≤ Module.finrank ℝ (LinearMap.range (M (g z) + (M (g z)).flip))) :
    ∃ D : (σ → ℝ) →ₗ[ℝ] Three, Function.Surjective D ∧
      ∃ L : (σ → ℝ) →ₗ[ℝ] ℝ, (∀ z, evaluate a z ×₃ evaluate b z = L z • D z) ∧
      (∀ z, G z → ∃ r : ℝ, r ≠ 0 ∧ g z = r • D z) ∧
      ∃ B : Three →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ, ∀ s z, M s z = B (s ×₃ D z) := by
  obtain ⟨x,hx⟩ := hg.inhabited
  let m := fun ij : Fin 3 × Fin 3 => Minors.minor a b ij.1 ij.2
  have hn : ∃ ij, m ij ≠ 0 := by
    by_contra! h
    have hh : ∀ i j, eval x (Minors.minor a b i j) = (0:ℝ) * (0:ℝ) := by
      intro i j
      change eval x (m (i,j)) = _
      rw [h,map_zero,zero_mul]
    apply crossProduct_ne_zero_iff_linearIndependent.mpr (hind x hx)
    rw [scale_minors x (w := fun _ _ => 0) hh,zero_smul]
  obtain ⟨p,hp,hd⟩ := hcommon
  obtain ⟨P,_,hclass,hP⟩ := classify m (fun ij => quadratics ha hb ij.1 ij.2)
    hn ⟨p,hp,fun ij => hd ij.1 ij.2⟩
  have hd' : ∀ i j, P ∣ Minors.minor a b i j := fun i j => hP (i,j)
  rcases hclass with hl|hq
  · obtain ⟨L,D,hD⟩ := product_linear ha hb hl hd' hg.inhabited hind
    have R : Restoration G g M :=
      ⟨hg,hkill,fun z hz => not_line_of_sym_rank _ (hsym z hz)⟩
    have line : ∀ z, G z → ∃ r : ℝ, r ≠ 0 ∧ g z = r • D z := by
      intro z hz
      have hn := crossProduct_ne_zero_iff_linearIndependent.mpr (hind z hz)
      obtain ⟨e,f⟩ := hker z hz
      obtain ⟨r,hr,he⟩ := kernel_line _ _ _ hn e f (R.nonzero hz)
      rw [hD] at he hn
      have hl' : L z ≠ 0 := fun h => hn (by rw [h,zero_smul])
      exact ⟨r * L z,mul_ne_zero hr hl',by rw [MulAction.mul_smul,← he]⟩
    have hf : Module.finrank ℝ Three = 2 + 1 := by simp [Three]
    have hspan := (small_loss R 2 hf le_rfl).2
    obtain ⟨hs,hB⟩ := cross_factor_of_restorations D M G g hg.inhabited hg.steps hspan line hkill
    exact ⟨D,hs,L,hD,line,hB⟩
  · have R : Restoration G g M :=
      ⟨hg,hkill,fun z hz => not_line_of_sym_rank _ (hsym z hz)⟩
    obtain ⟨v,hv⟩ := fixed_line ha hb hq hd' hind hker (fun _ hz => R.nonzero hz)
    have inc : Submodule.span ℝ (g '' {z | G z}) ≤ Submodule.span ℝ {v} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      exact hv z hz
    have lower := (span_restorations_ge_three R).trans (Submodule.finrank_mono inc)
    have upper : Module.finrank ℝ (Submodule.span ℝ {v}) ≤ 1 :=
      finrank_span_le_card ({v} : Set Three)
    omega

end Graver.Divisor

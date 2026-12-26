import Graver.Divisor.Isotropic
import Mathlib.Analysis.Normed.Module.Basic
import Graver.Deletion.Kernel
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Combinatorics.Pigeonhole

/-! # Signed cancellation on the five labels in Section 5

The transported matrix may be chosen independently at each dependence
vector. No polynomial dependence of that matrix on the parameter is
needed. The coefficients extracted below belong to the fixed rates.
-/
noncomputable section
namespace Graver.Divisor
open Matrix Graver.Deletion

variable {K V ι : Type*} [Field K]

/-- A quadratic vanishing on the good domain vanishes on the whole space.
Two nonzero samples along each line through one good point suffice. -/
theorem quadratic_extension [AddCommGroup V] [Module K V] {G : V → Prop}
    (hg : GoodParameters K G) (B : V →ₗ[K] V →ₗ[K] K)
    (hz : ∀ x, G x → B x x = 0) (v : V) : B v v = 0 := by
  obtain ⟨x,hx⟩ := hg.inhabited
  obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := hg.steps x hx v
  have eq (c : K) (hc : c ≠ 0) (hv : G (x + c • v)) :
      B x v + B v x + c * B v v = 0 := by
    have h := hz _ hv
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hz x hx,
      zero_add] at h
    apply (mul_eq_zero.mp (show c * (B x v + B v x + c * B v v) = 0 from ?_)).resolve_left hc
    rw [← h]
    ring
  have h := sub_eq_zero.mpr (add_left_cancel ((eq a ha ha').trans (eq b hb hb').symm))
  rw [← sub_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)

variable [Fintype ι]

/-- The signed sum of the two evaluations at Sν is zero. -/
theorem cancel_signed [DecidableEq ι] (e : ι → K) (S : Matrix ι ι K)
    (hs : Sᵀ = S) (x : ι → K) (hk : S *ᵥ x = 0) :
    (diagonal e * S + S * diagonal e).toBilin' x x = 0 := by
  rw [toBilin'_apply',add_mulVec,← mulVec_mulVec,hk,mulVec_zero,zero_add,
    ← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hs,hk,zero_dotProduct]

def signs (K : Type*) [Field K] (c : ι → Bool) (i : ι) : K :=
  if c i then 1 else -1

/-- Missing edges join opposite colors. Their coefficients in the
weighted matrix vanish regardless of the transported values. -/
theorem signed_agreement [DecidableEq ι] {moving : ι → ι → Prop}
    (c : ι → Bool) (hc : ∀ i j, moving i j → c i ≠ c j)
    (s S : Matrix ι ι K) (fixed : ∀ i j, ¬ moving i j → S i j = s i j) :
    diagonal (signs K c) * S + S * diagonal (signs K c) =
    diagonal (signs K c) * s + s * diagonal (signs K c) := by
  ext i j
  simp only [Matrix.add_apply,diagonal_mul,mul_diagonal]
  by_cases hm : moving i j
  · have hn := hc i j hm
    unfold signs
    cases hi : c i <;> cases hj : c j <;> simp [hi,hj] at hn ⊢
  · rw [fixed i j hm]

/-- The relevant variation hypothesis. Scalar multiples of dependence
vectors yield exactly the same equations. -/
def Varies (s : Matrix ι ι K) (moving : ι → ι → Prop) (x : ι → K) : Prop :=
  ∃ S : Matrix ι ι K, Sᵀ = S ∧ S *ᵥ x = 0 ∧
    ∀ i j, ¬ moving i j → S i j = s i j

/-- Coefficient extraction by polarization of the fixed signed form. -/
theorem same_color_zero [NeZero (2 : K)]
    {moving : ι → ι → Prop} {s : Matrix ι ι K}
    {G : (ι → K) → Prop} (hg : GoodParameters K G)
    (vary : ∀ x, G x → Varies s moving x)
    (c : ι → Bool) (hc : ∀ i j, moving i j → c i ≠ c j)
    (i j : ι) (he : c i = c j) : s i j = 0 := by
  classical
  let D := diagonal (signs K c)
  let A := D * s + s * D
  have van (x : ι → K) : A.toBilin' x x = 0 := by
    apply quadratic_extension hg
    intro y hy
    obtain ⟨S,hs,hk,hf⟩ := vary y hy
    unfold A D
    rw [← signed_agreement c hc s S hf]
    exact cancel_signed _ _ hs _ hk
  have off : A i j + A j i = 0 := by
    have h := van (Pi.single i 1 + Pi.single j 1)
    simp only [map_add,LinearMap.add_apply,van,zero_add,add_zero,toBilin'_single] at h
    exact (add_comm _ _).trans h
  have eq : s i j = s j i := by
    obtain ⟨x,hx⟩ := hg.inhabited
    obtain ⟨S,hs,_,hf⟩ := vary x hx
    rw [← hf i j (fun h => hc i j h he),← hf j i (fun h => hc j i h he.symm)]
    exact congrArg (fun M : Matrix ι ι K => M j i) hs
  simp only [A,D,Matrix.add_apply,diagonal_mul,mul_diagonal,signs,he,eq] at off
  have h' : 2 * (2 * s j i) = 0 := by
    cases hj : c j <;> simp only [hj,Bool.false_eq_true,if_false,if_true] at off
    · rw [← neg_eq_zero,← off]; ring
    · rw [← off]; ring
  rw [eq]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (NeZero.ne _))).resolve_left
    (NeZero.ne _)

/-- Every triple of distinct labels has at least one nonzero rate. -/
def NoTriangle (s : Matrix ι ι K) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → s i j = 0 → s i k = 0 → s j k = 0 → False

theorem nonbipartite [NeZero (2 : K)] {s : Matrix ι ι K}
    {moving : ι → ι → Prop} (five : 5 ≤ Fintype.card ι)
    (no : NoTriangle s) {G : (ι → K) → Prop} (hg : GoodParameters K G)
    (vary : ∀ x, G x → Varies s moving x) :
    ¬ ∃ c : ι → Bool, ∀ i j, moving i j → c i ≠ c j := by
  classical
  rintro ⟨c,hc⟩
  obtain ⟨b,hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := 2)
    (by simp; omega)
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp hb
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi hj hk
  have same := same_color_zero hg vary c hc
  exact no i j k hij hik hjk (same i j (hi.trans hj.symm))
    (same i k (hi.trans hk.symm)) (same j k (hj.trans hk.symm))

/-- Section 5 through the final rank conclusion. -/
theorem rank_from_variation [NeZero (2 : K)] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s : Matrix ι ι K}
    (M : V →ₗ[K] V →ₗ[K] K) (P : ι → V) (diag : ∀ i, M (P i) (P i) = 0)
    (five : 5 ≤ Fintype.card ι) (no : NoTriangle s)
    {G : (ι → K) → Prop} (hg : GoodParameters K G)
    (vary : ∀ x, G x → Varies s (fun i j =>
      M (P i) (P j) + M (P j) (P i) ≠ 0) x) :
    3 ≤ Module.finrank K (LinearMap.range (M + M.flip)) :=
  interpolant_rank M P diag (nonbipartite five no hg vary)

/-- Specialization to any nonempty real open set of dependence vectors. -/
theorem nonbipartite_open {s : Matrix ι ι ℝ} {moving : ι → ι → Prop}
    (five : 5 ≤ Fintype.card ι) (no : NoTriangle s)
    {O : Set (ι → ℝ)} (ho : IsOpen O) (hne : O.Nonempty)
    (vary : ∀ x ∈ O, Varies s moving x) :
    ¬ ∃ c : ι → Bool, ∀ i j, moving i j → c i ≠ c j :=
  nonbipartite five no (open_parameters (fun x => x ∈ O) hne ho) vary

/-- A linear interpolant on the unnormalized columns realizes the fixed
rates on the old pairs. No values on missing pairs are prescribed. -/
def Transported [AddCommGroup V] [Module K V]
    (s : Matrix ι ι K) (moving : ι → ι → Prop) (P : ι → V) : Prop :=
  ∃ H : V →ₗ[K] V →ₗ[K] K, ∀ i j, ¬ moving i j →
    H (P i) (P j) + H (P j) (P i) = s i j

section
variable [AddCommGroup V] [Module K V]
  {s : Matrix ι ι K} {moving : ι → ι → Prop} {P : ι → V}

omit [Fintype ι] in
/-- Undoing column normalization in both slots of the interpolant
cancels exactly the reciprocal factors in the transported rates. -/
theorem Transported.of_normalized (Q : ι → V) (w : ι → K)
    (scale : ∀ i, P i = w i • Q i) (H : V →ₗ[K] V →ₗ[K] K)
    (rates : ∀ i j, ¬ moving i j →
      w i * w j * (H (Q i) (Q j) + H (Q j) (Q i)) = s i j) :
    Transported s moving P := by
  refine ⟨H,?_⟩
  intro i j hij
  rw [← rates i j hij,scale i,scale j]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem Transported.varies (h : Transported s moving P) {x : ι → K}
    (dep : ∑ i, x i • P i = 0) : Varies s moving x := by
  obtain ⟨H,rates⟩ := h
  let B := H + H.flip
  refine ⟨Matrix.of (fun i j => B (P i) (P j)),?_,?_,rates⟩
  · ext i j
    exact add_comm _ _
  · funext i
    have hm := congrArg (B (P i)) dep
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hm
    simpa only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply,
      mul_comm] using hm

end

open Topology Filter
section RealVariation
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Varying a single column realizes every nearby dependence vector.
The affine normalization of the dependence is unnecessary. -/
theorem open_dependences {s : Matrix ι ι ℝ} {moving : ι → ι → Prop}
    {P : ι → V} {x : ι → ℝ} (dep : ∑ i, x i • P i = 0)
    (d : ι) (hd : x d ≠ 0)
    (actual : ∀ᶠ Q in 𝓝 P, Transported s moving Q) :
    ∀ᶠ y in 𝓝 x, Varies s moving y := by
  classical
  let r := fun y : ι → ℝ => ∑ i, y i • P i
  let Q := fun (y : ι → ℝ) i => P i - if i = d then (y d)⁻¹ • r y else 0
  have cr : Continuous r := continuous_finset_sum _ fun i _ =>
    (continuous_apply i).smul continuous_const
  have cd : ContinuousAt (fun y : ι → ℝ => y d) x := (continuous_apply _).continuousAt
  have ct : ContinuousAt Q x := by
    apply continuousAt_pi.mpr
    intro i
    unfold Q
    split
    · exact continuousAt_const.sub ((cd.inv₀ hd).smul cr.continuousAt)
    · exact continuousAt_const.sub continuousAt_const
  have hx : Q x = P := by
    funext i
    simp [Q,r,dep]
  have ht : Tendsto Q (𝓝 x) (𝓝 P) := by simpa [hx] using ct.tendsto
  filter_upwards [ht.eventually actual,cd.eventually_ne hd] with y hQ hy
  apply hQ.varies
  simp only [Q,smul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single d (f := fun i => y i •
    (if i = d then (y d)⁻¹ • r y else 0))]
  · rw [if_pos rfl,smul_inv_smul₀ hy]
    exact sub_self _
  · intro i _ hi; simp [hi]
  · simp

/-- With five labels in homogeneous four-space a dependence always
exists. The geometric input is precisely transport to nearby columns. -/
theorem nonbipartite_columns [FiniteDimensional ℝ V]
    {s : Matrix ι ι ℝ} {moving : ι → ι → Prop}
    (five : 5 ≤ Fintype.card ι) (no : NoTriangle s)
    (dim : Module.finrank ℝ V < Fintype.card ι)
    {P : ι → V} (actual : ∀ᶠ Q in 𝓝 P, Transported s moving Q) :
    ¬ ∃ c : ι → Bool, ∀ i j, moving i j → c i ≠ c j := by
  have h : ¬ LinearIndependent ℝ P := fun e => (not_le_of_gt dim) e.fintype_card_le_finrank
  obtain ⟨x,dep,d,hd⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨O,ho,hop,hx⟩ := mem_nhds_iff.mp (open_dependences dep d hd actual)
  exact nonbipartite_open five no hop ⟨x,hx⟩ (fun _ hy => ho hy)

theorem rank_from_columns [FiniteDimensional ℝ V] {s : Matrix ι ι ℝ}
    (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (P : ι → V) (diag : ∀ i, M (P i) (P i) = 0)
    (five : 5 ≤ Fintype.card ι) (no : NoTriangle s)
    (dim : Module.finrank ℝ V < Fintype.card ι)
    (actual : ∀ᶠ Q in 𝓝 P, Transported s (fun i j =>
      M (P i) (P j) + M (P j) (P i) ≠ 0) Q) :
    3 ≤ Module.finrank ℝ (LinearMap.range (M + M.flip)) :=
  interpolant_rank M P diag (nonbipartite_columns five no dim actual)

end RealVariation

end Graver.Divisor

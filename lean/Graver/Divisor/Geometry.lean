import Graver.Deletion.Common
import Graver.Deletion.Kernel

/-! # The common-factor geometry of Proposition 6.1

Use arbitrary anchor labels and homogeneous coordinates in any real
four-space. The transfer from the differential identity is stated
explicitly. No assertion about a graph fiber is inferred from one
velocity assignment. -/

namespace Graver.Divisor
open Matrix Module Submodule Graver.Deletion Graver.Deletion.Common

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The algebraic data on the four anchor columns and one restored
motion. All remaining geometric hypotheses are separate. -/
structure Setup (P : ι → V) (D : V →ₗ[ℝ] Three) (B : Three →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (M : Three →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (t : Three) : Prop where
  four : finrank ℝ V = 4
  anchors : span ℝ (Set.range P) = ⊤
  onto : Function.Surjective D
  factor : ∀ s z, M s z = B (s ×₃ D z)
  diagonal : ∀ i s, M s (P i) (P i) = 0
  rank : 3 ≤ finrank ℝ (LinearMap.range (M t + (M t).flip))

variable {P : ι → V} {D : V →ₗ[ℝ] Three} {B : Three →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {M : Three →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {t : Three}

/-- Evaluation of the transpose Bᵀ on a position column. -/
noncomputable def dualPoint (B : Three →ₗ[ℝ] V →ₗ[ℝ] ℝ) (p : V) : Three :=
  ![B ![1,0,0] p,B ![0,1,0] p,B ![0,0,1] p]

omit [FiniteDimensional ℝ V] in
theorem evaluation (B : Three →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s : Three) (p : V) :
    B s p = s ⬝ᵥ dualPoint B p := by
  have coord : s 0 • (![1,0,0] : Three) + s 1 • (![0,1,0] : Three) +
      s 2 • (![0,0,1] : Three) = s := by
    funext i
    fin_cases i <;> simp
  nth_rw 1 [← coord]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  simp [dualPoint,vec3_dotProduct,add_assoc]
  rfl

theorem parallel {x y : Three} (hx : x ≠ 0) (h : x ×₃ y = 0) :
    ∃ a : ℝ, y = a • x := by
  have he : x ×₃ (x ×₃ y) = (x ⬝ᵥ y) • x - (x ⬝ᵥ x) • y := by
    funext i
    fin_cases i <;> simp [cross_apply,vec3_dotProduct] <;> ring
  rw [h,map_zero] at he
  refine ⟨(x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ y),?_⟩
  rw [MulAction.mul_smul,sub_eq_zero.mp he.symm,
    inv_smul_smul₀ (mt dotProduct_self_eq_zero.mp hx)]

namespace Setup
variable (H : Setup P D B M t)
include H

omit [FiniteDimensional ℝ V] in
theorem span_images : span ℝ (Set.range (D ∘ P)) = ⊤ := by
  rw [Set.range_comp,← Submodule.map_span,H.anchors,Submodule.map_top,
      LinearMap.range_eq_top.mpr H.onto]

/-- Projective columns with nonzero D-image still span at least a
three-space. This avoids a case count on stationary anchors. -/
theorem active_span :
    finrank ℝ V ≤ finrank ℝ (span ℝ (Set.range (fun i : {i // D (P i) ≠ 0} => P i.val))) + 1 := by
  let Q := fun i : {i // D (P i) ≠ 0} => P i.val
  have h : span ℝ (Set.range (D ∘ P)) ≤ (span ℝ (Set.range Q)).map D := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D (P i) ∈ _
    by_cases hz : D (P i) = 0
    · rw [hz]; exact Submodule.zero_mem _
    exact ⟨P i,subset_span ⟨⟨i,hz⟩,rfl⟩,rfl⟩
  rw [H.span_images,top_le_iff] at h
  have hc := Submodule.finrank_map_le D (span ℝ (Set.range Q))
  rw [h,finrank_top] at hc
  have hf : finrank ℝ Three = 3 := by simp [Three]
  rw [H.four]
  rw [hf] at hc
  exact Nat.add_le_add_right hc 1

omit [FiniteDimensional ℝ V] in
theorem diag_cross (i : ι) : D (P i) ×₃ dualPoint B (P i) = 0 := by
  have he (s : Three) := H.diagonal i s
  simp only [H.factor,evaluation,dotProduct_comm _ (dualPoint B (P i)),
    triple_product_permutation (dualPoint B (P i))] at he
  exact dotProduct_self_eq_zero.mp (he _)

/-- Among active columns, at least one has a nonzero transpose image.
Otherwise all their mutual rates vanish. -/
theorem active_nonzero : ∃ i, D (P i) ≠ 0 ∧ dualPoint B (P i) ≠ 0 := by
  by_contra! h
  let Q := fun i : {i // D (P i) ≠ 0} => P i.val
  apply impossible_zero_rates (M t) Q H.rank H.active_span (fun i => H.diagonal i.val t)
  intro i j
  rw [map_sub]
  simp only [Q,H.factor,evaluation,h _ i.property,h _ j.property,
    dotProduct_zero,sub_zero]

omit [FiniteDimensional ℝ V] in
theorem rank_B : 2 ≤ finrank ℝ (LinearMap.range B) := by
  by_contra! hc
  obtain ⟨x,hx⟩ := not_line_of_sym_rank (M t) H.rank 0
  have hn : M t x ≠ 0 := by simpa using hx 0
  have e : span ℝ ({M t x} : Set (V →ₗ[ℝ] ℝ)) = LinearMap.range B := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply (span_singleton_le_iff_mem _ _).mpr
      exact ⟨_,(H.factor t x).symm⟩
    · rw [finrank_span_singleton hn]; omega
  obtain ⟨y,hy⟩ := not_line_of_sym_rank (M t) H.rank (M t x)
  have hm : M t y ∈ span ℝ ({M t x} : Set (V →ₗ[ℝ] ℝ)) := by
    rw [e]
    exact ⟨_,(H.factor t y).symm⟩
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hm
  exact hy c hc.symm

/-- The differential kernel inclusion from Section 6. -/
def Transfer (P : ι → V) (M : Three →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  ∀ i j, (∃ u, M u (P i) ≠ 0) → (∀ u, M u (P i) (P j) = 0) →
    ∀ s, M s (P i) = 0 → M s (P j) = 0

/-- The rank-two case is impossible. A nonzero kernel vector k and an
active anchor a with BᵀPₐ ≠ 0 force k ⟂ DPₐ. Choose c with k ⋅ DPc ≠ 0.
The direction DPₐ itself then violates kernel inclusion. -/
theorem injective (ht : Transfer P M) : Function.Injective B := by
  apply (injective_iff_map_eq_zero B).mpr
  intro k hk
  by_contra hn
  have hkspan : span ℝ {k} = LinearMap.ker B := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (span_singleton_le_iff_mem _ _).mpr hk
    · rw [finrank_span_singleton hn]
      have h := B.finrank_range_add_finrank_ker
      have hr := H.rank_B
      have hf : finrank ℝ Three = 3 := by simp [Three]
      omega
  have ortho (i : ι) : k ⬝ᵥ dualPoint B (P i) = 0 := by
    rw [← evaluation,hk,LinearMap.zero_apply]
  obtain ⟨a,ha,ha'⟩ := H.active_nonzero
  obtain ⟨r,hr⟩ := parallel ha (H.diag_cross a)
  have hr' : r ≠ 0 := fun e => ha' (by rw [hr,e,zero_smul])
  have hka := ortho a
  rw [hr,dotProduct_smul] at hka
  have hz := (smul_eq_zero.mp hka).resolve_left hr'
  obtain ⟨c,hc⟩ : ∃ c, k ⬝ᵥ D (P c) ≠ 0 := by
    by_contra! hall
    exact hn (anchors_detect _ H.span_images k hall)
  have hc' : D (P c) ≠ 0 := fun e => hc (by rw [e,dotProduct_zero])
  have hdual : dualPoint B (P c) = 0 := by
    obtain ⟨u,hu⟩ := parallel hc' (H.diag_cross c)
    have h := ortho c
    rw [hu,dotProduct_smul] at h
    rw [hu,(smul_eq_zero.mp h).resolve_right hc,zero_smul]
  have hcross : B (D (P a) ×₃ D (P c)) ≠ 0 := by
    intro e
    obtain ⟨m,hm⟩ := mem_span_singleton.mp (show D (P a) ×₃ D (P c) ∈ span ℝ {k}
      by rw [hkspan]; exact e)
    have h : (m • k) ⬝ᵥ D (P c) = 0 := by rw [hm,dotProduct_comm,dot_cross_self]
    rw [smul_dotProduct] at h
    rw [(smul_eq_zero.mp h).resolve_right hc,zero_smul] at hm
    obtain ⟨q,hq⟩ := parallel ha hm.symm
    exact hc (by rw [hq,dotProduct_smul,hz,smul_zero])
  have hm : M (D (P c)) (P a) ≠ 0 := by
    rw [H.factor,← cross_anticomm (D (P a)),map_neg]
    exact neg_ne_zero.mpr hcross
  apply hcross
  rw [← H.factor]
  exact ht a c ⟨_,hm⟩ (by intro s; rw [H.factor,evaluation,hdual,dotProduct_zero])
    _ (by rw [H.factor,cross_self,map_zero])

/-- Bracket condition for a pair whose two distinguished fields give
a nonzero mutual velocity. A differentiable derivation is separate. -/
def Brackets (P : ι → V) (D : V →ₗ[ℝ] Three)
    (M : Three →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  ∀ i j, M (D (P i)) (P j) ≠ 0 →
    ∃ s, M s (P i) (P j) ≠ 0 ∧ M s (P i) (P j) + M s (P j) (P i) = 0

omit [FiniteDimensional ℝ V] in
private theorem paired (i j : ι) (s : Three) (a : ℝ)
    (ha : dualPoint B (P j) = a • D (P j)) :
    M s (P i) (P j) = a * (s ⬝ᵥ (D (P i) ×₃ D (P j))) := by
  rw [H.factor,evaluation,ha,dotProduct_smul,dotProduct_comm,
    triple_product_permutation,smul_eq_mul]

omit [FiniteDimensional ℝ V] in
private theorem equal_of_nonzero (hb : Brackets P D M)
    (i j : ι) (a b : ℝ)
    (ha : dualPoint B (P i) = a • D (P i)) (hc : dualPoint B (P j) = b • D (P j))
    (hn : B (D (P i) ×₃ D (P j)) ≠ 0) : a = b := by
  obtain ⟨s,hs,he⟩ := hb i j (by rw [H.factor]; exact hn)
  rw [H.paired i j s b hc] at hs he
  rw [H.paired j i s a ha,← cross_anticomm (D (P i)),dotProduct_neg,
    mul_neg,← sub_eq_add_neg,← sub_mul] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (right_ne_zero_of_mul hs))).symm

/- If the pair maps to zero under B but the direction cross product
is nonzero, a third anchor crosses both with nonzero B-images. -/
omit [FiniteDimensional ℝ V] in
private theorem bridge {k : Three} (hk : k ≠ 0) (hb : B k = 0) :
    ∃ c, D (P c) ≠ 0 ∧ ∀ z : Three, z ≠ 0 → k ⬝ᵥ z = 0 →
      B (z ×₃ D (P c)) ≠ 0 := by
  have hkspan : span ℝ {k} = LinearMap.ker B := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (span_singleton_le_iff_mem _ _).mpr hb
    · rw [finrank_span_singleton hk]
      have h := B.finrank_range_add_finrank_ker
      have hr := H.rank_B
      have hf : finrank ℝ Three = 3 := by simp [Three]
      omega
  obtain ⟨c,hc⟩ : ∃ c, k ⬝ᵥ D (P c) ≠ 0 := by
    by_contra! hall
    exact hk (anchors_detect _ H.span_images k hall)
  refine ⟨c,fun e => hc (by rw [e,dotProduct_zero]),?_⟩
  intro z hz ho he
  obtain ⟨m,hm⟩ := mem_span_singleton.mp (show z ×₃ D (P c) ∈ span ℝ {k}
    by rw [hkspan]; exact he)
  have h : (m • k) ⬝ᵥ D (P c) = 0 := by rw [hm,dotProduct_comm,dot_cross_self]
  rw [smul_dotProduct] at h
  rw [(smul_eq_zero.mp h).resolve_right hc,zero_smul] at hm
  obtain ⟨q,hq⟩ := parallel hz hm.symm
  exact hc (by rw [hq,dotProduct_smul,ho,smul_zero])

/-- Both ranks of B are excluded together. No projective chart for a
center and no rank-two kernel-transfer assumption are used here. -/
theorem impossible_of_brackets (hb : Brackets P D M) : False := by
  let Q := fun i : {i // D (P i) ≠ 0} => P i.val
  apply impossible_zero_rates (M t) Q H.rank H.active_span (fun i => H.diagonal i.val t)
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  change M t (P i - P j) (P i - P j) = 0
  obtain ⟨a,ha⟩ := parallel hi (H.diag_cross i)
  obtain ⟨b,hb'⟩ := parallel hj (H.diag_cross j)
  have hq : D (P i) ×₃ D (P j) = 0 ∨ a = b := by
    by_cases hz : D (P i) ×₃ D (P j) = 0
    · exact .inl hz
    right
    by_cases hn : B (D (P i) ×₃ D (P j)) = 0
    · obtain ⟨c,hc,hbridge⟩ := H.bridge hz hn
      obtain ⟨d,hd⟩ := parallel hc (H.diag_cross c)
      exact (H.equal_of_nonzero hb i c a d ha hd
        (hbridge _ hi (by rw [dotProduct_comm,dot_self_cross]))).trans
        (H.equal_of_nonzero hb j c b d hb' hd
          (hbridge _ hj (by rw [dotProduct_comm,dot_cross_self]))).symm
    exact H.equal_of_nonzero hb i j a b ha hb' hn
  simp only [map_sub,LinearMap.sub_apply,H.diagonal,H.paired i j t b hb',H.paired j i t a ha]
  rw [← cross_anticomm (D (P i)),dotProduct_neg]
  rcases hq with h|h
  · simp [h]
  · rw [h]; ring

end Setup
end Graver.Divisor

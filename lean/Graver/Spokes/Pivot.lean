import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Proposition 4.3. Once a rank-two position map yields a local product
of two nonconstant arcs with fixed cross-distance, three distinct samples
from each arc suffice. This avoids mixed differentiation of the arcs. -/

namespace Graver.Spokes.Pivot

open scoped RealInnerProductSpace
open Submodule Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any two secants of one set from a common point on a sphere, using
three distinct points, are independent. -/
theorem secants {x y z o : E} (dx : x ≠ z) (dy : y ≠ z) (dxy : x ≠ y)
    (hx : ‖x - o‖ = ‖z - o‖) (hy : ‖y - o‖ = ‖z - o‖) :
    LinearIndependent ℝ ![x-z,y-z] := by
  have identity (p : E) (h : ‖p - o‖ = ‖z - o‖) :
      ⟪p-z,p-z⟫ + 2*⟪z-o,p-z⟫ = 0 := by
    have h' := congrArg (fun a : ℝ => a ^ 2) h
    change ‖p-o‖ ^ 2 = ‖z-o‖ ^ 2 at h'
    have eq : p-o = (z-o) + (p-z) := by abel
    rw [eq,norm_add_sq_real] at h'
    rw [real_inner_self_eq_norm_sq]
    linear_combination h'
  refine linearIndependent_fin2.mpr ⟨sub_ne_zero.mpr dy, ?_⟩
  intro a h
  change a • (y-z) = x-z at h
  have p := identity x hx
  rw [← h, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right] at p
  have product : (a*(a-1)) * ⟪y-z,y-z⟫ = 0 := by
    linear_combination p - a * identity y hy
  have nz := (real_inner_self_pos.mpr (sub_ne_zero.mpr dy)).ne'
  rcases mul_eq_zero.mp ((mul_eq_zero.mp product).resolve_right nz) with ha|ha
  · rw [ha,zero_smul] at h
    exact dx (sub_eq_zero.mp h.symm)
  · rw [sub_eq_zero.mp ha,one_smul] at h
    exact dxy (sub_left_inj.mp h.symm)

/-- Polarizing four equal distances gives orthogonal secants. -/
theorem rectangle {x x' y y' : E} (a : ‖x-y‖ = ‖x-y'‖)
    (b : ‖x'-y‖ = ‖x'-y'‖) : ⟪x-x',y-y'⟫ = 0 := by
  have h : ‖x-y‖ ^ 2 = ‖x-y'‖ ^ 2 := by rw [a]
  have g : ‖x'-y‖ ^ 2 = ‖x'-y'‖ ^ 2 := by rw [b]
  simp only [norm_sub_sq_real] at h g
  simp only [inner_sub_left,inner_sub_right]
  linear_combination (g - h) / 2

/-- Orthogonality to all generators extends to their span. -/
private theorem orthogonal_span {u v : Fin 2 → E}
    (h : ∀ i j, ⟪u i, v j⟫ = 0) :
    span ℝ (Set.range v) ≤ (span ℝ (Set.range u))ᗮ := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply (mem_orthogonal _ _).mpr
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i j
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
  | smul a x _ hx => rw [real_inner_smul_left,hx,mul_zero]

variable [FiniteDimensional ℝ E]

/-- Three distinct points from each of two arcs at fixed cross-distance
require ambient dimension at least four. -/
theorem three_by_three (X Y : Fin 3 → E) (hx : Function.Injective X)
    (hy : Function.Injective Y) (r : ℝ) (cross : ∀ i j, ‖X i - Y j‖ = r) :
    4 ≤ finrank ℝ E := by
  let u : Fin 2 → E := ![X 0-X 2,X 1-X 2]
  let v : Fin 2 → E := ![Y 0-Y 2,Y 1-Y 2]
  have a : LinearIndependent ℝ u :=
    secants (o := Y 2) (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
      (by rw [cross,cross]) (by rw [cross,cross])
  have b : LinearIndependent ℝ v :=
    secants (o := X 2) (hy.ne (by decide)) (hy.ne (by decide)) (hy.ne (by decide))
      (by rw [norm_sub_rev (Y 0),norm_sub_rev (Y 2),cross,cross])
      (by rw [norm_sub_rev (Y 1),norm_sub_rev (Y 2),cross,cross])
  have h : ∀ i j, ⟪u i,v j⟫ = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u,v] <;>
      apply rectangle <;> rw [cross,cross]
  have le := Submodule.finrank_mono (orthogonal_span h)
  have eq := (span ℝ (Set.range u)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card a, Fintype.card_fin] at eq
  rw [finrank_span_eq_card b, Fintype.card_fin] at le
  omega

section Anchor

variable {ι R : Type*} [AddCommGroup R] [Module ℝ R]

/-- A rate lying in both independent lines is zero. -/
private theorem in_both {x y t : R} (h : LinearIndependent ℝ ![x,y])
    (hx : ∃ c : ℝ, t = c • x) (hy : ∃ c : ℝ, t = c • y) : t = 0 := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  by_cases h0 : a = 0
  · rw [ha,h0,zero_smul]
  · exfalso
    apply (linearIndependent_fin2.mp h).2 (a⁻¹*b)
    change (a⁻¹*b) • y = x
    rw [mul_smul, ← hb, ha, inv_smul_smul₀ h0]

/-- For a three- or four-element basis L and two induced anchor sets
A,B of size at least three, there are two common pins. Their connecting
pair is implied by independence of the anchor lines. -/
theorem common_pins (L A B : Finset ι)
    (size : L.card ≤ 4) (sa : 3 ≤ A.card) (sb : 3 ≤ B.card)
    (al : A ⊆ L) (bl : B ⊆ L)
    (x y : R) (h : LinearIndependent ℝ ![x,y]) (rate : ι → ι → R)
    (ra : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∃ c : ℝ, rate p q = c • x)
    (rb : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∃ c : ℝ, rate p q = c • y) :
    ∃ p ∈ A, p ∈ B ∧ ∃ q ∈ A, q ∈ B ∧ p ≠ q ∧ rate p q = 0 := by
  classical
  have cap := Finset.card_le_card (Finset.union_subset al bl)
  have eq := Finset.card_union_add_card_inter A B
  have two : 1 < (A ∩ B).card := by omega
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp two
  obtain ⟨pa,pb⟩ := Finset.mem_inter.mp hp
  obtain ⟨qa,qb⟩ := Finset.mem_inter.mp hq
  exact ⟨p,pa,pb,q,qa,qb,ne,in_both h (ra p pa q qa ne) (rb p pb q qb ne)⟩

/-- Finite samples from a local product, after pinning the triangle. -/
def ProductSamples (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∃ X Y : Fin 3 → E, Function.Injective X ∧ Function.Injective Y ∧
    ∃ r : ℝ, ∀ i j, ‖X i - Y j‖ = r

/-- Numerical conclusion of Proposition 4.3. The geometric inputs are a
lower bound of three on the star rank, the two anchor sets in the
low-rank case, and the local product supplied by independent rates after
pinning. No differentiability assumptions about the samples are needed. -/
theorem mover_count {d m ρ : ℕ} (bound : ρ + m ≤ d) (lower : 3 ≤ ρ)
    (ambient : finrank ℝ E = 3)
    (x y : R) (ind : LinearIndependent ℝ ![x,y]) (rate : ι → ι → R)
    (anchors : ρ = 3 ∨ ρ = 4 →
      ∃ L A B : Finset ι, L.card = ρ ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧ A ⊆ L ∧ B ⊆ L ∧
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∃ c : ℝ, rate p q = c • x) ∧
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∃ c : ℝ, rate p q = c • y) ∧
        (∀ p ∈ A, p ∈ B → ∀ q ∈ A, q ∈ B → p ≠ q → rate p q = 0 → ProductSamples E)) :
    m + 5 ≤ d := by
  by_contra bad
  obtain ⟨L,A,B,sz,sa,sb,al,bl,ra,rb,prod⟩ := anchors (by omega)
  obtain ⟨p,pa,pb,q,qa,qb,ne,z⟩ :=
    common_pins L A B (by omega) sa sb al bl x y ind rate ra rb
  obtain ⟨X,Y,ix,iy,r,cross⟩ := prod p pa pb q qa qb ne z
  have dim := three_by_three X Y ix iy r cross
  omega

end Anchor
end Graver.Spokes.Pivot


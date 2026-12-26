import Graver.Divisor.Rational
import Graver.Divisor.Selection

/-! A one-dimensional pinned kernel admits a polynomial section through
a nonzero multiple of any chosen nonzero vector at a generic placement. -/
noncomputable section
namespace Graver.Divisor
open Module Submodule Matrix MvPolynomial Graver.Deletion.Common
open scoped Classical

variable {σ α : Type*} [Fintype σ] [DecidableEq σ]


private theorem augmentedSystem (C : α → Equation σ) (p w : Space σ)
    (hw : w ∈ pinnedKernel C p) (dim : finrank ℝ (pinnedKernel C p) = 1)
    (r : σ) (nz : w r ≠ 0) :
    ∃ (S : σ → Equation σ) (j : σ), (atPoint (jacobian S) p).det ≠ 0 ∧
      atPoint (jacobian S) p *ᵥ w = w r • (Pi.single j 1 : Space σ) := by
  let Q : Option α → Equation σ := fun a => a.elim (Equation.coordinate r) C
  let R : Option α → Dual ℝ (Space σ) := fun a => ((Q a).linear p).toLinearMap
  have full : (span ℝ (Set.range R)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    have h (a : Option α) : R a u = 0 :=
      (mem_dualCoannihilator u).mp hu _ (subset_span ⟨a,rfl⟩)
    have old : u ∈ pinnedKernel C p := fun i => h (some i)
    have nw : (⟨w,hw⟩ : pinnedKernel C p) ≠ 0 := fun e =>
      nz (congrFun (congrArg Subtype.val e) r)
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nw).mp dim ⟨u,old⟩
    have eq : c • w = u := congrArg Subtype.val hc
    have kill : c * w r = 0 := (congrFun eq r).trans (h none)
    change u = 0
    rw [← eq,(mul_eq_zero.mp kill).resolve_right nz,zero_smul]
  obtain ⟨κ,a,inj,sp,li⟩ := exists_linearIndependent' ℝ R
  letI : Finite κ := li.finite
  letI : Fintype κ := Fintype.ofFinite κ
  have size := Subspace.finrank_add_finrank_dualCoannihilator_eq (span ℝ (Set.range R))
  rw [full,finrank_bot,add_zero,← sp,finrank_span_eq_card li,Module.finrank_pi] at size
  let e := Fintype.equivOfCardEq size.symm
  let S := fun j => Q (a (e j))
  let A := atPoint (jacobian S) p
  have act (j : σ) (x : Space σ) : (A *ᵥ x) j = R (a (e j)) x := apply_system S p x j
  have invert : Function.Injective A.mulVec := by
    intro x y eq
    have hy : x-y ∈ (span ℝ (Set.range R)).dualCoannihilator := by
      rw [← sp,mem_dualCoannihilator]
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨k,rfl⟩ := hf
        obtain ⟨j,rfl⟩ := e.surjective k
        simp only [Function.comp_apply,map_sub,← act,mulVec_sub,eq,sub_self,Pi.zero_apply]
      | zero => rfl
      | add g l _ _ hg hl => rw [LinearMap.add_apply,hg,hl,add_zero]
      | smul c g _ hg => rw [LinearMap.smul_apply,hg,smul_zero]
    rw [full] at hy
    exact sub_eq_zero.mp hy
  have old (j : σ) (h : a (e j) ≠ none) : (A *ᵥ w) j = 0 := by
    obtain ⟨i,he⟩ := Option.ne_none_iff_exists'.mp h
    rw [act,he]
    exact (mem_pinnedKernel.mp hw) i
  obtain ⟨j,ej⟩ : ∃ j, a (e j) = none := by
    apply Classical.byContradiction
    intro no
    have h (j : σ) : a (e j) ≠ none := fun h => no ⟨j,h⟩
    have eq : w = 0 := invert (by rw [mulVec_zero]; exact funext fun i => old i (h i))
    exact nz (congrFun eq r)
  refine ⟨S,j,isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    (mulVec_injective_iff_isUnit.mp invert)),?_⟩
  funext i
  by_cases ij : i = j
  · subst i
    rw [act,ej,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    rfl
  · rw [old i (fun h => ij (e.injective (inj (h.trans ej.symm)))),
      Pi.smul_apply,Pi.single_eq_of_ne ij,smul_zero]


private theorem polynomialTest (E : Equation σ) (W : σ → MvPolynomial σ ℚ) (z : Space σ) :
    aeval z (∑ j, E.row j * W j) = E.linear z (fun j => aeval z (W j)) := by
  let v : Space σ := fun j => aeval z (W j)
  have expand : ∑ j, v j • (Pi.single j 1 : Space σ) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change _ = E.linear z v
  nth_rw 1 [← expand]
  simp only [map_sum,map_mul,Equation.row_eval,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- The adjugate column is a polynomial section. The original generic
placement forces every unused row to vanish identically on it. -/
theorem regularLineThrough (C : α → Equation σ) (p : Space σ)
    (gen : AlgebraicIndependent ℚ p) (dim : finrank ℝ (pinnedKernel C p) = 1)
    (w : Space σ) (hw : w ∈ pinnedKernel C p) (r : σ) (nz : w r ≠ 0) :
    ∃ (W : σ → MvPolynomial σ ℚ) (c : ℝ), c ≠ 0 ∧
      (fun j => aeval p (W j)) = c • w ∧
      ∀ z : Space σ, (fun j => aeval z (W j)) ∈ pinnedKernel C z := by
  obtain ⟨S,j,ns,eq⟩ := augmentedSystem C p w hw dim r nz
  let A := atPoint (jacobian S) p
  let W := fun k => (jacobian S).adjugate k j
  have ev : (fun k => aeval p (W k)) = A.adjugateᵀ j := by
    unfold A atPoint
    rw [← AlgHom.map_adjugate]
    rfl
  have h := congrArg (fun v => A.adjugate *ᵥ v) eq
  change A.adjugate *ᵥ (A *ᵥ w) = A.adjugate *ᵥ _ at h
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,mulVec_smul,
    mulVec_single_one] at h
  have base : (fun k => aeval p (W k)) = ((w r)⁻¹ * A.det) • w := by
    rw [ev,MulAction.mul_smul,h,inv_smul_smul₀ nz]
  refine ⟨W,_,mul_ne_zero (inv_ne_zero nz) ns,base,?_⟩
  intro z i
  have ident : ∑ k, (C i).row k * W k = 0 := by
    apply gen.eq_zero_of_aeval_eq_zero
    rw [polynomialTest,base,map_smul,(mem_pinnedKernel.mp hw) i,smul_zero]
  rw [← polynomialTest,ident,map_zero]

theorem regularLine (C : α → Equation σ) (p : Space σ)
    (gen : AlgebraicIndependent ℚ p) (dim : finrank ℝ (pinnedKernel C p) = 1) :
    ∃ W : σ → MvPolynomial σ ℚ, (fun j => aeval p (W j)) ≠ 0 ∧
      ∀ z : Space σ, (fun j => aeval z (W j)) ∈ pinnedKernel C z := by
  letI : Nontrivial (pinnedKernel C p) := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℝ (pinnedKernel C p))
  obtain ⟨w,hw⟩ := exists_ne (0 : pinnedKernel C p)
  have nz : w.val ≠ 0 := fun e => hw (Subtype.ext e)
  obtain ⟨r,nr⟩ := Function.ne_iff.mp nz
  obtain ⟨W,c,nc,base,h⟩ := regularLineThrough C p gen dim w.val w.property r nr
  exact ⟨W,base.symm ▸ smul_ne_zero nc nz,h⟩

theorem regularLineAlong (C : α → Equation σ) (F : Three → Space σ) (x : Three)
    (gen : AlgebraicIndependent ℚ (F x)) (dim : finrank ℝ (pinnedKernel C (F x)) = 1) :
    ∃ w : Three → Space σ, RegularVec F x w ∧ w x ≠ 0 ∧
      ∀ y, w y ∈ pinnedKernel C (F y) := by
  obtain ⟨W,nw,h⟩ := regularLine C (F x) gen dim
  refine ⟨fun y i => aeval (F y) (W i),?_,nw,fun y => h (F y)⟩
  intro i
  exact ⟨W i,1,Filter.Eventually.of_forall (by intro y; simp)⟩



end Graver.Divisor

import Graver.Divisor.Pinned
import Mathlib.Data.Set.Card

/-! # Choosing independent pinned constraints and three free slots -/
noncomputable section
namespace Graver.Divisor
open Matrix Module Submodule Graver.Deletion.Common
open scoped Classical
variable {σ α : Type*} [Fintype σ] [DecidableEq σ]

def pinnedKernel (C : α → Equation σ) (z : Space σ) : Submodule ℝ (Space σ) where
  carrier := {w | ∀ i, (C i).linear z w = 0}
  add_mem' := by intro x y hx hy i; rw [map_add,hx,hy,add_zero]
  zero_mem' := by intro i; rw [map_zero]
  smul_mem' := by intro c x hx i; rw [map_smul,hx,smul_zero]

omit [Fintype σ] [DecidableEq σ] in
theorem mem_pinnedKernel {C : α → Equation σ} {z w : Space σ} :
    w ∈ pinnedKernel C z ↔ ∀ i, (C i).linear z w = 0 := Iff.rfl

structure Selection (C : α → Equation σ) (z : Space σ) where
  S : σ → Equation σ
  u : Fin 3 ↪ σ
  slots : ∀ i, ∃ j, S (u i) = Equation.coordinate j
  old : ∀ j, j ∉ Set.range u → ∃ i, S j = C i
  nonsingular : (atPoint (jacobian S) z).det ≠ 0
  same : ∀ w, w ∈ pinnedKernel C z ↔
    ∀ j, j ∉ Set.range u → (atPoint (jacobian S) z *ᵥ w) j = 0

theorem apply_system (S : σ → Equation σ) (z w : Space σ) (i : σ) :
    (atPoint (jacobian S) z *ᵥ w) i = (S i).linear z w := by
  have hp : HasFDerivAt (constraints S)
      (ContinuousLinearMap.pi (fun i => (S i).linear z)) z :=
    hasFDerivAt_pi.mpr (fun i => (S i).derivative z)
  have he := (derivative_constraints S z).unique hp
  exact congrFun (DFunLike.congr_fun he w) i

private abbrev Cov (σ : Type*) := Dual ℝ (Space σ)

omit [Fintype σ] [DecidableEq σ] in
private theorem kills_span (w : Space σ) (T : Set (Cov σ)) :
    w ∈ (span ℝ T).dualCoannihilator ↔ ∀ f ∈ T, f w = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · exact fun h f hf => h f (subset_span hf)
  intro h f hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => rfl
  | add g l _ _ hg hl => rw [LinearMap.add_apply,hg,hl,add_zero]
  | smul a g _ hg => rw [LinearMap.smul_apply,hg,smul_zero]

omit [Fintype σ] [DecidableEq σ] in
private theorem old_kernel (C : α → Equation σ) (z : Space σ) :
    (span ℝ (Set.range (fun i => ((C i).linear z).toLinearMap))).dualCoannihilator =
      pinnedKernel C z := by
  ext w
  simp only [kills_span,Set.forall_mem_range,mem_pinnedKernel]
  rfl

omit [DecidableEq σ] in
private theorem count (T : Set (Cov σ)) (h : LinearIndependent ℝ (Subtype.val : T → Cov σ)) :
    T.ncard + finrank ℝ (span ℝ T).dualCoannihilator = Fintype.card σ := by
  letI : Finite T := h.finite
  letI := Fintype.ofFinite T
  have hr := finrank_span_eq_card h
  rw [Subtype.range_coe] at hr
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq (span ℝ T)
  rw [hr,Module.finrank_pi] at hd
  rw [← Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact hd

private def coords (σ : Type*) [Fintype σ] : σ → Cov σ :=
  fun i => (Equation.proj i).toLinearMap

omit [DecidableEq σ] in
private theorem full_kernel (U : Set (Cov σ))
    (h : Set.range (coords σ) ⊆ span ℝ U) : (span ℝ U).dualCoannihilator = ⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  change w = 0
  funext i
  exact (mem_dualCoannihilator w).mp hw _ (h ⟨i,rfl⟩)

omit [Fintype σ] [DecidableEq σ] in
private theorem free_indices {T U : Set (Cov σ)} (e : σ ≃ U)
    (hc : (U \ T).ncard = 3) :
    ∃ u : Fin 3 ↪ σ, ∀ j, j ∈ Set.range u ↔ (e j).val ∉ T := by
  have fin : (U \ T).Finite := Set.finite_of_ncard_ne_zero (by omega)
  letI := fin.fintype
  rw [← Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at hc
  let d := Fintype.equivOfCardEq (α:=Fin 3) (β:=↥(U \ T)) (by simpa using hc.symm)
  let a := fun i : Fin 3 => (⟨(d i).val,(d i).property.1⟩ : U)
  have hi : Function.Injective a := by
    intro i j h
    exact d.injective (Subtype.ext (congrArg (fun t : U => t.val) h))
  let u : Fin 3 ↪ σ := ⟨e.symm ∘ a,e.symm.injective.comp hi⟩
  refine ⟨u,?_⟩
  intro j
  constructor
  · rintro ⟨i,rfl⟩
    change (e (e.symm (a i))).val ∉ T
    rw [e.apply_symm_apply]
    exact (d i).property.2
  · intro h
    obtain ⟨i,he⟩ := d.surjective ⟨(e j).val, (e j).property,h⟩
    refine ⟨i,e.injective ?_⟩
    change e (e.symm (a i)) = e j
    rw [e.apply_symm_apply]
    exact Subtype.ext (congrArg (fun t : ↥(U \ T) => t.val) he)

/-- Choose a basis of the old constraints, then extend by three coordinate
rows. Each output slot is recorded along with its source. -/
theorem select_system (C : α → Equation σ) (z : Space σ)
    (dim : finrank ℝ (pinnedKernel C z) = 3) : Nonempty (Selection C z) := by
  let R : α → Cov σ := fun i => ((C i).linear z).toLinearMap
  obtain ⟨T,ht,hspan,hli⟩ := exists_linearIndependent ℝ (Set.range R)
  have old : (span ℝ T).dualCoannihilator = pinnedKernel C z := by
    rw [hspan]; exact old_kernel C z
  have cnt := count T hli
  rw [old,dim] at cnt
  have hli' : LinearIndepOn ℝ id T := hli
  obtain ⟨U,hu,hinc,hcov,hU⟩ := exists_linearIndepOn_id_extension hli'
    (Set.subset_union_left (t := Set.range (coords σ)))
  have full : (span ℝ U).dualCoannihilator = ⊥ :=
    full_kernel U (fun _ h => hcov (.inr h))
  have hliU : LinearIndependent ℝ (Subtype.val : U → Cov σ) := hU
  have cU := count U hliU
  rw [full,finrank_bot,add_zero] at cU
  letI : Finite U := hliU.finite
  have finT : T.Finite := hli.finite
  have cd : (U \ T).ncard = 3 := by
    rw [Set.ncard_diff hinc finT]; omega
  letI := Fintype.ofFinite U
  let e : σ ≃ U := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Set.Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card,cU])
  obtain ⟨u,hur⟩ := free_indices e cd
  have rep (j : σ) : ∃ E : Equation σ, (E.linear z).toLinearMap = (e j).val ∧
      (j ∈ Set.range u → ∃ k, E = Equation.coordinate k) ∧
      (j ∉ Set.range u → ∃ i, E = C i) := by
    by_cases hj : j ∈ Set.range u
    · have hn := (hur j).mp hj
      obtain ⟨k,hk⟩ := (hu (e j).property).resolve_left hn
      exact ⟨Equation.coordinate k,hk,fun _ => ⟨k,rfl⟩,fun h => (h hj).elim⟩
    · have ht' : (e j).val ∈ T := by by_contra h; exact hj ((hur j).mpr h)
      obtain ⟨i,hi⟩ := ht ht'
      exact ⟨C i,hi,fun h => (hj h).elim,fun _ => ⟨i,rfl⟩⟩
  choose S hs hslot hold using rep
  have eq (j : σ) (w : Space σ) :
      (atPoint (jacobian S) z *ᵥ w) j = (e j).val w := by
    rw [apply_system,← hs]
    rfl
  refine ⟨S,u,fun i => hslot (u i) ⟨i,rfl⟩,hold,?_,?_⟩
  · apply isUnit_iff_ne_zero.mp
    apply (isUnit_iff_isUnit_det _).mp
    apply mulVec_injective_iff_isUnit.mp
    intro v w he
    have h : v-w ∈ (span ℝ U).dualCoannihilator := by
      rw [kills_span]
      intro f hf
      obtain ⟨j,hj⟩ := e.surjective ⟨f,hf⟩
      have eq' : (e j).val = f := congrArg Subtype.val hj
      rw [map_sub,← eq',← eq,← eq,he,sub_self]
    rw [full] at h
    exact sub_eq_zero.mp h
  · intro w
    rw [← old,kills_span]
    constructor
    · intro hw j hj
      rw [eq]
      apply hw
      by_contra h
      exact hj ((hur j).mpr h)
    · intro hw f hf
      obtain ⟨j,hj⟩ := e.surjective ⟨f,hinc hf⟩
      have eq' : (e j).val = f := congrArg Subtype.val hj
      rw [← eq',← eq]
      exact hw j (fun h => (hur j).mp h (eq' ▸ hf))

namespace Selection
variable {C : α → Equation σ} {z : Space σ} (d : Selection C z)

theorem free_apply (s : Three) (i : Fin 3) : freeSlots d.u s (d.u i) = s i := by
  simp [freeSlots,ContinuousLinearMap.sum_apply,Finset.sum_apply,
    Pi.single_apply, d.u.injective.eq_iff]

theorem free_outside (s : Three) (j : σ) (hj : j ∉ Set.range d.u) :
    freeSlots d.u s j = 0 := by
  have hn (i : Fin 3) : j ≠ d.u i := fun e => hj ⟨i,e.symm⟩
  simp [freeSlots,ContinuousLinearMap.sum_apply,Finset.sum_apply,Pi.single_apply,hn]

/-- Read a pinned tangent vector in the three chosen free coordinates. -/
def read : pinnedKernel C z →ₗ[ℝ] Three :=
  LinearMap.pi (fun i => (LinearMap.proj (d.u i)).comp
    ((atPoint (jacobian d.S) z).mulVecLin.comp (pinnedKernel C z).subtype))

theorem read_eq (v : pinnedKernel C z) (i : Fin 3) :
    d.read v i = (atPoint (jacobian d.S) z *ᵥ v.val) (d.u i) := rfl

theorem read_bijective : Function.Bijective d.read := by
  have hi : Function.Injective (atPoint (jacobian d.S) z).mulVecLin :=
    mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d.nonsingular))
  constructor
  · intro v w he
    apply Subtype.ext
    apply hi
    funext j
    by_cases hj : j ∈ Set.range d.u
    · obtain ⟨i,rfl⟩ := hj
      exact congrFun he i
    · exact ((d.same v.val).mp v.property j hj).trans ((d.same w.val).mp w.property j hj).symm
  · intro s
    obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hi (freeSlots d.u s)
    change atPoint (jacobian d.S) z *ᵥ v = freeSlots d.u s at hv
    have hm : v ∈ pinnedKernel C z := by
      apply (d.same v).mpr
      intro j hj
      rw [hv,d.free_outside s j hj]
    refine ⟨⟨v,hm⟩,?_⟩
    funext i
    rw [d.read_eq]
    exact (congrFun hv (d.u i)).trans (d.free_apply s i)

/-- The canonical tangent frame associated to this choice of coordinates. -/
def frame : Three ≃ₗ[ℝ] ↥(pinnedKernel C z) :=
  (LinearEquiv.ofBijective d.read d.read_bijective).symm

theorem frame_eq (s : Three) :
    atPoint (jacobian d.S) z *ᵥ (d.frame s).val = freeSlots d.u s := by
  funext j
  by_cases hj : j ∈ Set.range d.u
  · obtain ⟨i,rfl⟩ := hj
    have h : d.read (d.frame s) = s :=
      (LinearEquiv.ofBijective d.read d.read_bijective).apply_symm_apply s
    rw [← d.read_eq,d.free_apply,h]
  · rw [(d.same _).mp (d.frame s).property j hj,d.free_outside s j hj]

theorem impossible_selected {ι : Type*} (gen : AlgebraicIndependent ℚ z)
    {I : ι → Fin 3 → σ} {i j : Fin 3 → σ} {a b : Test} {M : Form}
    (H : AtBase z (fun s => (d.frame s).val) I i j a b M) : False :=
  impossible_pinned gen d.S d.u d.nonsingular d.frame_eq H

end Selection

/-- Only an arbitrary family of distances and pinned coordinates and a
three-dimensional kernel are required to select the tangent frame. -/
theorem select_frame {ι : Type*} (C : α → Equation σ) (z : Space σ)
    (gen : AlgebraicIndependent ℚ z)
    (dim : finrank ℝ (pinnedKernel C z) = 3) :
    ∃ V : Three ≃ₗ[ℝ] ↥(pinnedKernel C z),
      ∀ (I : ι → Fin 3 → σ) (i j : Fin 3 → σ) (a b : Test) (M : Form),
        ¬ AtBase z (fun s => (V s).val) I i j a b M := by
  obtain ⟨d⟩ := select_system C z dim
  exact ⟨d.frame,fun _ _ _ _ _ _ => d.impossible_selected gen⟩

end Graver.Divisor

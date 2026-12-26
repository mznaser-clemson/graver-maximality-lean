import Graver.Bridge.Branches
import Graver.Motions

/-! Rank loss on a one-motion graph. The remaining geometric inputs
are an interpolating family of restored motions and the realization of
its two tests when the pinned dimension is three. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Module Spokes Complete Finset

structure FamilyAt (S : Type) [AddCommGroup S] [Module ℝ S] where
  G : Vec → Prop
  openG : IsOpen {z | G z}
  ne : ∃ z, G z
  g : Vec → S
  M : S →ₗ[ℝ] Vec →ₗ[ℝ] Covector
  kill : ∀ z, G z → M (g z) z = 0
  sym : ∀ z, G z → 3 ≤ finrank ℝ (LinearMap.range (M (g z) + (M (g z)).flip))

variable {S : Type} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]

structure TwoTests (H : FamilyAt S) (e : Three ≃ₗ[ℝ] S) where
  A : Test
  B : Test
  ind : ∀ z, H.G z → IndependentAt A B z
  ha : ∀ z, H.G z → A z (e.symm (H.g z)) = 0
  hb : ∀ z, H.G z → B z (e.symm (H.g z)) = 0
  frame : AnchorFrame (H.M.comp e.toLinearMap) A B
  σ : Type
  F : Three → σ → ℝ
  x : Three
  chart : ChartAt F x (H.M.comp e.toLinearMap) A B

theorem pinned_four (H : FamilyAt S)
    (realize : ∀ e : Three ≃ₗ[ℝ] S, Nonempty (TwoTests H e)) : 4 ≤ finrank ℝ S := by
  have r : Restoration H.G H.g H.M :=
    ⟨open_parameters H.G H.ne H.openG,H.kill,fun z hz => not_line_of_sym_rank _ (H.sym z hz)⟩
  have ge := (span_restorations_ge_three r).trans (Submodule.finrank_le _)
  by_contra! lt
  have equal : finrank ℝ Three = finrank ℝ S := by simp [Three]; omega
  let e := LinearEquiv.ofFinrankEq _ _ equal
  obtain ⟨t⟩ := realize e
  refine impossible_restoration t.chart t.frame (G:=H.G) (g:=fun z => e.symm (H.g z))
    ⟨H.openG,H.ne,t.ind,t.ha,t.hb,?_,?_⟩
  · intro z hz
    simp [H.kill z hz]
  · intro z hz
    change 3 ≤ finrank ℝ (LinearMap.range (H.M (e (e.symm (H.g z))) + (H.M (e (e.symm (H.g z)))).flip))
    rw [e.apply_symm_apply]
    exact H.sym z hz

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000
variable {n : ℕ} {F : Family (Edge n)} {U : Finset (Fin n)} {v : Fin n}

theorem loss_identity (sub : incl F (onSet U)) (hv : v ∈ U) (large : 4 ≤ U.card)
    (line : finrank (FieldAt n) (Motions F (onSet U)) = 1) :
    spatial n F = spatial n (without F v) +
      finrank (FieldAt n) (Motions (without F v) (onSet (U.erase v))) + 2 := by
  have ret : incl (without F v) (onSet (U.erase v)) := by
    rintro e ⟨he,h⟩
    exact ⟨mem_erase.mpr ⟨fun a => h (.inl a),(sub e he).1⟩,
      mem_erase.mpr ⟨fun a => h (.inr a),(sub e he).2⟩⟩
  have a := dimension sub
  have b := dimension ret
  rw [line,Complete.formula (spatial_rules n),if_neg (by omega)] at a
  rw [Complete.formula (spatial_rules n),card_erase_of_mem hv,if_neg (by omega)] at b
  omega

theorem loss_six (sub : incl F (onSet U)) (hv : v ∈ U) (large : 4 ≤ U.card)
    (line : finrank (FieldAt n) (Motions F (onSet U)) = 1)
    (H : FamilyAt S)
    (dim : finrank ℝ S = finrank (FieldAt n) (Motions (without F v) (onSet (U.erase v))))
    (realize : ∀ e : Three ≃ₗ[ℝ] S, Nonempty (TwoTests H e)) :
    spatial n (without F v) + 6 ≤ spatial n F := by
  rw [loss_identity sub hv large line,← dim]
  have := pinned_four H realize
  omega
end Graver.Deletion

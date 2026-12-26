import Graver.Bridge.Loss
import Graver.Bridge.PinEquations
import Graver.Bridge.Physical
import Graver.Coprime.Projective
import Graver.Divisor.Isotropic
import Graver.Divisor.ChooseTests

/-! The rank loss criterion with the actual distance equations,
arbitrary pin clique, and homogeneous test rows. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Coordinates Matrix Module Spokes Complete Finset
open Graver.Placement

variable {n : ℕ} {U X : Finset (Fin n)} {A F : Family (Edge n)}
  {v : Fin n} {p : Slot n → ℝ}

def slots (i : Fin n) (k : Fin 3) : Slot n := (i,k)
def columnAt (p : Slot n → ℝ) (i : Fin n) : Vec :=
  Divisor.point (Divisor.selectSlots (slots i) p)

abbrev SpaceAt (p : Slot n → ℝ) (U X : Finset (Fin n)) (A : Family (Edge n)) :=
  ↥(Divisor.pinnedKernel (equations U X A) p)

structure Realization (p : Slot n → ℝ) (U X : Finset (Fin n)) (A : Family (Edge n)) where
  a : Fin 4 → Fin n
  L : Vec ≃ₗ[ℝ] Vec
  cols : ∀ k, L (basisFrame k) = columnAt p (a k)
  G : Vec → Prop
  ne : ∃ z, G z
  op : IsOpen {z | G z}
  g : Vec → SpaceAt p U X A
  M : SpaceAt p U X A →ₗ[ℝ] Vec →ₗ[ℝ] Covector
  interpolates : ∀ k s q, M s (columnAt p (a k)) (Divisor.point q) =
    (q - Divisor.selectSlots (slots (a k)) p) ⬝ᵥ Divisor.selectSlots (slots (a k)) s.val
  kill : ∀ z, G z → M (g z) z = 0
  nonbip : ∀ z, G z → ¬ ∃ color : Option (Fin 4) → Bool, ∀ i j,
    let P := fun k => Option.elim k z (fun r => columnAt p (a r))
    M (g z) (P i) (P j) + M (g z) (P j) (P i) ≠ 0 → color i ≠ color j

namespace Realization
variable (H : Realization p U X A)

theorem rank (z : Vec) (hz : H.G z) :
    3 ≤ finrank ℝ (LinearMap.range (H.M (H.g z) + (H.M (H.g z)).flip)) := by
  apply Divisor.interpolant_rank _ (fun k : Option (Fin 4) =>
    Option.elim k z (fun r => columnAt p (H.a r))) _ (H.nonbip z hz)
  rintro (_|i)
  · exact DFunLike.congr_fun (H.kill z hz) z
  · have eq := H.interpolates i (H.g z) (Divisor.selectSlots (slots (H.a i)) p)
    rw [sub_self,zero_dotProduct] at eq
    exact eq

abbrev BasisAt (p : Slot n → ℝ) (U X : Finset (Fin n)) (A : Family (Edge n)) :=
  Three ≃ₗ[ℝ] SpaceAt p U X A

def test (e : BasisAt p U X A) (i : Fin n) :=
  actual p (fun s => (e s).val) (slots i)

def coeff (i : Fin n) := H.L.symm (columnAt p i)
def testL (e : BasisAt p U X A) (i : Fin n) := (test e i).comp H.L.toLinearMap
def interp (e : BasisAt p U X A) := pull H.L (H.M.comp e.toLinearMap)

/-- Extra geometric data used only for a three-dimensional tangent space. -/
structure Variations (e : BasisAt p U X A) (i j : Fin n) : Prop where
  anchors : ∀ r t, PhysicalVariation (fun s => H.interp e s (basisFrame r))
    (fun s => H.interp e s (basisFrame t)) (basisFrame t)
  outer : ∀ r, PhysicalVariation (fun s => H.interp e s (basisFrame r))
    (H.testL e i).flip (H.coeff i)
  generic : (∀ r, ¬ (∀ s, H.interp e s (basisFrame r) = (H.testL e i).flip s)) →
    (∀ r, ¬ (∀ s, H.interp e s (basisFrame r) = (H.testL e j).flip s)) →
    (∀ r, H.coeff i r ≠ 0) ∧ (∀ r, H.coeff j r ≠ 0) ∧ Separated (H.coeff i) (H.coeff j)
  paths : ∀ P Q (D : Coefficients (H.interp e) (H.testL e i) (H.testL e j)
    (H.coeff i) (H.coeff j) P Q), Projective.PhysicalTransport D

structure TestData (e : BasisAt p U X A) where
  i : Fin n
  j : Fin n
  independent : ∃ z, H.G z ∧ IndependentAt (test e i) (test e j) z
  ha : ∀ z, H.G z → test e i z (e.symm (H.g z)) = 0
  hb : ∀ z, H.G z → test e j z (e.symm (H.g z)) = 0
  variation : H.Variations e i j

theorem open_test (e : BasisAt p U X A) (i j : Fin n) :
    IsOpen {z | IndependentAt (test e i) (test e j) z} := by
  have aux (k : Fin n) : Continuous (fun z => Signed.evaluate (polynomials (test e k)) z) := by
    have eq : (fun z => Signed.evaluate (polynomials (test e k)) z) =
        Divisor.testRows p (fun s => (e s).val) (slots k) := funext fun z => (test_eval _ _).symm
    rw [eq]
    exact LinearMap.continuous_of_finiteDimensional _
  exact Divisor.open_independent (aux i) (aux j)

theorem test_diag (e : BasisAt p U X A) (i : Fin n) :
    H.testL e i (H.coeff i) = 0 := by
  simp only [testL,coeff,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact actual_zero _

def frame (e : BasisAt p U X A) (t : H.TestData e) :
    AnchorFrame (H.M.comp e.toLinearMap) (test e t.i) (test e t.j) where
  L := H.L
  c := H.coeff t.i
  d := H.coeff t.j
  data := by
    apply SpatialFrameData.frame
    refine ⟨?_,H.test_diag e t.i,H.test_diag e t.j,t.variation.anchors,t.variation.outer,t.variation.generic⟩
    intro k s
    rw [pull_apply,H.cols,LinearMap.comp_apply]
    have eq := H.interpolates k (e s) (Divisor.selectSlots (slots (H.a k)) p)
    rw [sub_self,zero_dotProduct] at eq
    exact eq
  transport := fun P Q D => (t.variation.paths P Q D).transport

theorem four (gen : AlgebraicIndependent ℚ p)
    (tests : ∀ d : Divisor.Selection (equations U X A) p, Nonempty (H.TestData d.frame)) :
    4 ≤ finrank ℝ (SpaceAt p U X A) := by
  have R : Restoration H.G H.g H.M :=
    ⟨open_parameters H.G H.ne H.op,H.kill,fun z hz => not_line_of_sym_rank _ (H.rank z hz)⟩
  have ge := (span_restorations_ge_three R).trans (Submodule.finrank_le _)
  by_contra! lt
  obtain ⟨d⟩ := Divisor.select_system (equations U X A) p
    (show finrank ℝ (SpaceAt p U X A) = 3 by omega)
  let e := d.frame
  obtain ⟨t⟩ := tests d
  have ph : Physical p (fun s => (e s).val) (fun k => slots (H.a k)) (H.M.comp e.toLinearMap) :=
    ⟨H.L,H.cols,fun k s q => H.interpolates k (e s) q⟩
  have rr : Restored (H.M.comp e.toLinearMap) (test e t.i) (test e t.j)
      (fun z => H.G z ∧ IndependentAt (test e t.i) (test e t.j) z)
      (fun z => e.symm (H.g z)) := by
    refine ⟨H.op.inter (open_test e t.i t.j),t.independent,fun _ a => a.2,
      fun _ a => t.ha _ a.1,fun _ a => t.hb _ a.1,?_,?_⟩
    · intro z hz
      simp [H.kill z hz.1]
    · intro z hz
      change 3 ≤ finrank ℝ (LinearMap.range (H.M (e (e.symm (H.g z))) + (H.M (e (e.symm (H.g z)))).flip))
      rw [e.apply_symm_apply]
      exact H.rank z hz.1
  exact d.impossible_selected gen (ph.base rr (H.frame e t))
end Realization

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem graph_loss (gen : AlgebraicIndependent ℚ p) (sub : incl F (onSet U))
    (hv : v ∈ U) (line : finrank (FieldAt n) (Motions F (onSet U)) = 1)
    (inside : X ⊆ U.erase v) (big : 3 ≤ X.card) (clique : incl (onSet X) F)
    (H : Realization p (U.erase v) X (without F v))
    (tests : ∀ d : Divisor.Selection (equations (U.erase v) X (without F v)) p,
      Nonempty (H.TestData d.frame)) :
    spatial n (without F v) + 6 ≤ spatial n F := by
  have old : incl (without F v) (onSet (U.erase v)) := by
    rintro e ⟨he,h⟩
    exact ⟨mem_erase.mpr ⟨fun a => h (.inl a),(sub e he).1⟩,
      mem_erase.mpr ⟨fun a => h (.inr a),(sub e he).2⟩⟩
  have keep : incl (onSet X) (without F v) := by
    intro e h
    exact ⟨clique e h,fun t => (mem_erase.mp (inside (Complete.inside h t))).1 rfl⟩
  have dim := kernel_dim gen inside big keep old
  have four := H.four gen tests
  unfold SpaceAt at four
  have card := card_le_card inside
  rw [card_erase_of_mem hv] at card
  rw [loss_identity sub hv (by omega) line,← dim]
  omega
end Graver.Deletion

import Graver.Bridge.Field
import Graver.Frame.RegularLine

/-! Only the original placement needs the nonbipartite and
interpolation results. Extend its restored line and restrict to
a neighborhood where every original moving pair is still moving. -/
noncomputable section
namespace Graver.Deletion.Anchors
open Common Cross Coprime Matrix Module Spokes Complete Finset Filter Topology
open Graver.Placement Divisor
variable {n : ℕ} {U X : Finset (Fin n)} {F : Family (Edge n)}
  {v : Fin n} {p : Slot n → ℝ}

variable (D : Anchors p v)

def five (z : Vec) (i : Option (Fin 4)) := Option.elim i z (fun r => columnAt p (D.a r))
def rate (w : Slot n → ℝ) (z : Vec) (i j : Option (Fin 4)) :=
  D.fieldOp w (D.five z i) (D.five z j) + D.fieldOp w (D.five z j) (D.five z i)

def Odd (w : Slot n → ℝ) (z : Vec) :=
  ¬ ∃ c : Option (Fin 4) → Bool, ∀ i j, D.rate w z i j ≠ 0 → c i ≠ c j

theorem near_odd {w : Three → Slot n → ℝ}
    (hw : RegularVec (vary p v) (basePt p v) w)
    (odd : D.Odd (w (basePt p v)) (columnAt p v)) :
    ∀ᶠ z in 𝓝 (columnAt p v), D.Odd (w (normalize z)) z := by
  let z₀ := columnAt p v
  have wn : ContinuousAt (fun z => w (normalize z)) z₀ := by
    apply ContinuousAt.comp _ (normalize_cont (basePt p v))
    rw [norm_col]
    exact (hw.differentiable (vary_diff p v _)).continuousAt
  have pc (i) : ContinuousAt (fun z => D.five z i) z₀ := by
    cases i
    · exact continuousAt_id
    · exact continuousAt_const

  have eval (i j) : ContinuousAt
      (fun z => D.fieldOp (w (normalize z)) (D.five z i) (D.five z j)) z₀ := by
    have fi := D.L.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp (pc i)
    have fj := pc j
    change ContinuousAt (fun z => D.L.symm (D.five z i)) z₀ at fi
    simp only [fieldOp,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,vcol]
    have summ {ι : Type} (s : Finset ι) (f : Vec → ι → ℝ)
        (hf : ∀ i, ContinuousAt (fun z => f z i) z₀) :
        ContinuousAt (fun z => ∑ i ∈ s, f z i) z₀ := by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [sum_empty]; exact continuousAt_const
      | @insert a s ha ih => simp only [sum_insert ha]; exact (hf a).add ih
    refine summ univ _ (fun r => ((continuous_apply r).continuousAt.comp fi).mul ?_)
    refine summ univ _ (fun k => ?_)
    exact (((continuous_apply k.castSucc).continuousAt.comp fj).sub
      (((continuous_apply 3).continuousAt.comp fj).mul continuousAt_const)).mul
        ((continuous_apply (D.a r,k)).continuousAt.comp wn)
  have keep (i j) : ∀ᶠ z in 𝓝 z₀,
      D.rate (w (basePt p v)) z₀ i j ≠ 0 → D.rate (w (normalize z)) z i j ≠ 0 := by
    by_cases h : D.rate (w (basePt p v)) z₀ i j = 0
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    have nz : D.rate (w (normalize z₀)) z₀ i j ≠ 0 := by
      change D.rate (w (normalize (Divisor.point (basePt p v)))) _ _ _ ≠ 0
      rwa [norm_col]
    exact (((eval i j).add (eval j i)).eventually_ne nz).mono fun _ ne _ => ne
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (keep i))]
    with z h
  rintro ⟨c,hc⟩
  exact odd ⟨c,fun i j ne => hc i j (h i j ne)⟩


def fieldAt (U X : Finset (Fin n)) (F : Family (Edge n)) :=
  D.fieldOp.comp (pinnedKernel (equations (U.erase v) X (without F v)) p).subtype

structure Restorable (U X : Finset (Fin n)) (F : Family (Edge n)) : Prop where
  kill : ∀ w ∈ pinnedKernel (PinnedSystem U X F v) p, D.fieldOp w (columnAt p v) = 0
  odd : ∀ w ∈ pinnedKernel (PinnedSystem U X F v) p, w ≠ 0 → D.Odd w (columnAt p v)

theorem restore_from_one (gen : AlgebraicIndependent ℚ p)
    (dim : finrank ℝ (pinnedKernel (PinnedSystem U X F v) p) = 1)
    (h : D.Restorable U X F) :
    ∃ H : Realization p (U.erase v) X (without F v),
      H.a = D.a ∧ H.L = D.L ∧ H.M = D.fieldAt U X F ∧ H.G (columnAt p v) ∧
      ∀ z, H.G z → ∀ i ∈ neighbors F v,
      ∑ k : Fin 3, (z k.castSucc - z 3 * p (i,k)) * (H.g z).val (i,k) = 0 := by
  let y₀ := basePt p v
  let z₀ := columnAt p v
  obtain ⟨w,hw,nw,valid⟩ := regularLineAlong (PinnedSystem U X F v) (vary p v) y₀
    (by rwa [show y₀ = basePt p v from rfl,vary_base])
    (by rwa [show y₀ = basePt p v from rfl,vary_base])
  have base := valid y₀
  rw [show y₀ = basePt p v from rfl,vary_base] at base
  have near := D.near_odd hw (h.odd _ base nw)

  have nz : ∀ᶠ z in 𝓝 z₀, z 3 ≠ 0 :=
    (continuous_apply (3 : Fin 4)).continuousAt.eventually_ne (by simp [z₀,columnAt,Divisor.point])
  have cont : Tendsto normalize (𝓝 z₀) (𝓝 y₀) := by
    have h' := (normalize_cont y₀).tendsto
    rw [norm_col] at h'
    exact h'
  have move := cont.eventually (D.persist gen hw (h.kill _ base))
  obtain ⟨O,hO,op,mem⟩ := mem_nhds_iff.mp (near.and (nz.and move))
  let g : Vec → Survive p U X F v := fun z => ⟨w (normalize z),retain (valid _)⟩
  have killed (z) (hz : z ∈ O) : D.fieldAt U X F (g z) z = 0 := by
    change D.fieldOp (w (normalize z)) z = 0
    have ez := homogenize z (hO hz).2.1
    calc
      _ = D.fieldOp (w (normalize z)) (z 3 • Divisor.point (normalize z)) := by rw [ez]
      _ = 0 := by rw [map_smul,(hO hz).2.2,smul_zero]
  refine ⟨⟨D.a,D.L,D.cols,(· ∈ O),⟨z₀,mem⟩,op,g,D.fieldAt U X F,?_,killed,?_⟩,
    rfl,rfl,rfl,mem,?_⟩
  · intro i s q
    change D.fieldOp s.val (columnAt p (D.a i)) (Divisor.point q) = _
    rw [D.at_anchor,eval_vcol]
    rfl
  · exact fun z hz => (hO hz).1
  · exact fun z hz => homogeneous_spokes (valid _) (hO hz).2.1

end Graver.Deletion.Anchors

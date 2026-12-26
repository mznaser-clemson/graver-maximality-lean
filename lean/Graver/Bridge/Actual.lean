import Graver.Bridge.PlacementLoss
import Graver.Divisor.Stress

noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset Filter Topology Submodule
open Graver.Placement Divisor

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1100000

variable {n : ℕ} {U X : Finset (Fin n)} {F B : Family (Edge n)}
  {v x : Fin n} {p : Slot n → ℝ}

def field (p w : Slot n → ℝ) (i : Fin n) := vcol p i w

theorem self (p w : Slot n → ℝ) (i : Fin n) : field p w i (columnAt p i) = 0 := by
  unfold field columnAt
  rw [eval_vcol]
  simp [basePt]

theorem evaluation (p w : Slot n → ℝ) (f : Edge n) :
    Stress.rate (columnAt p) (field p w) f.val.1 f.val.2 =
      -(pairing n w (pinnedRow p (.inr f))) := by
  have eq : pairing n w (pinnedRow p (.inr f)) =
      ∑ k, (p (f.val.1,k) - p (f.val.2,k)) * (w (f.val.1,k) - w (f.val.2,k)) := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    exact (distance_value p w f).symm.trans (rate_formula p w f)
  rw [eq,Stress.rate,LinearMap.sub_apply,map_sub,map_sub,self,self]
  unfold field columnAt
  rw [eval_vcol,eval_vcol]
  simp [basePt,slots,selectSlots,Fin.sum_univ_three,vec3_dotProduct]
  ring

theorem pin_zero {w : Slot n → ℝ} (hw : w ∈ pinnedKernel (equations U X F) p)
    {e : Edge n} (he : F e) :
    Stress.rate (columnAt p) (field p w) e.val.1 e.val.2 = 0 := by
  rw [evaluation,neg_eq_zero]
  exact (equation_iff p w (U:=U) (X:=X) (A:=F) ⟨.inr e,he⟩).mp
    ((mem_pinnedKernel.mp hw) _)

theorem full_if_missed {A T : Family (Edge n)} (sub : incl A T)
    (line : finrank (FieldAt n) (Motions A T) = 1) {e : Edge n} (inside : T e)
    (miss : ¬ (spatial n).spans A e) :
    spatial n (add A e) = spatial n T := by
  have h := dimension sub
  have lo := (spatial n).self_le A e
  have hi := (spatial n).mono (show incl (add A e) T from by
    rintro f (hf|rfl)
    exact sub f hf
    exact inside)
  unfold Spokes.Rank.spans at miss
  omega

theorem closed_pair (gen : AlgebraicIndependent ℚ p) (onU : incl F (onSet U))
    (line : finrank (FieldAt n) (Motions F (onSet U)) = 1)
    (sub : X ⊆ U) (big : 3 ≤ X.card) (cl : incl (onSet X) F)
    {w : Slot n → ℝ} (hw : w ∈ pinnedKernel (equations U X F) p) (nw : w ≠ 0)
    {e : Edge n} (he : onSet U e)
    (zero : Stress.rate (columnAt p) (field p w) e.val.1 e.val.2 = 0) :
    (spatial n).spans F e := by
  by_contra miss
  have addsub : incl (add F e) (onSet U) := by
    rintro f (hf|rfl)
    exact onU f hf
    exact he

  have dim := kernel_dim (A:=add F e) gen sub big (fun f h => Or.inl (cl f h)) addsub
  have d := dimension addsub
  rw [full_if_missed onU line he miss] at d
  have mem : w ∈ pinnedKernel (equations U X (add F e)) p := by
    rw [mem_pinnedKernel]
    rintro ⟨j|f,h⟩
    · exact mem_pinnedKernel.mp hw ⟨.inl j,h⟩
    · change F f ∨ f = e at h
      rcases h with h|rfl
      · exact mem_pinnedKernel.mp hw ⟨.inr f,h⟩
      · rw [evaluation,neg_eq_zero] at zero
        exact (equation_iff p w _).mpr zero
  rw [Submodule.finrank_eq_zero.mp (dim.trans (show finrank (FieldAt n)
    (Motions (add F e) (onSet U)) = 0 by omega))] at mem
  exact nw mem

end Graver.Deletion

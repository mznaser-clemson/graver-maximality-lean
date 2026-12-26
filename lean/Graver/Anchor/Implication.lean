import Graver.Anchor.Specialize
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Generic
open scoped Classical
variable {n : ℕ} {b k l z : Fin (n+1)} {s : FieldAt (n+1)}
  {A : Family (Edge (n+1))} {T : Finset (Fin (n+1))}

set_option maxHeartbeats 900000 in
theorem rotate (off : incl A (oldPairs b)) (kb : k ≠ b) (lb : l ≠ b)
    (size : T.card = 3) (out : b ∉ T) (kt : k ∉ T) (old : s ∈ Set.range (renameField b))
    {d : Row (n+1)} (stable : Stable b d)
    (bad : ¬ Kills (Full A T) d)
    (restore : ∀ w ∈ Full A T, leg b k w = 0 → leg b l w = 0 → d w = 0)
    (trial : ∃ w ∈ Full A T, leg b l w ≠ 0 ∧ omegaRow k l b s w = 0 ∧ d w = 0)
    (witness : ∃ w ∈ Full A T, omegaRow k l b s w ≠ 0 ∧ gap k l z s w = 0)
    (hz : z ∈ T) : Kills (Full A T) (gap k l z s) := by
  let V := Full A T
  let r := omegaRow k l b s
  have hit (w) (hw : w ∈ V) (lo : leg b l w = 0) (eq : r w = 0) : d w = 0 := by
    change omegaRow k l b s w = 0 at eq
    rw [omegaRow,LinearMap.sub_apply,LinearMap.smul_apply,lo,smul_zero,sub_zero] at eq
    exact restore w hw eq lo
  obtain ⟨t,ht,nt,et,dt⟩ := trial
  have test (w) (hw : w ∈ V) (eq : r w = 0) : d w = 0 := by
    let c := leg b l w / leg b l t
    have a : leg b l (w - c • t) = 0 := by
      unfold c
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nt,sub_self]
    have m := hit _ (V.sub_mem hw (V.smul_mem c ht)) a (by
      rw [map_sub,map_smul,eq,show r t = 0 from et,smul_zero,sub_zero])
    simpa only [map_sub,map_smul,dt,smul_zero,sub_zero] using m
  unfold Kills at bad
  push_neg at bad
  obtain ⟨q,hq,nq⟩ := bad
  have inv := turn_test hq nq test
  have small (w) (hw : w ∈ V) (e : d w = 0) : gap k l z s w = 0 := by
    rw [pin_eq ((full_iff.mp hw).2 z hz),neg_eq_zero]
    exact specialize off kb lb size out kt old stable inv w hw e
      (fun t => out (t ▸ hz))
  obtain ⟨u,hu,nu,gu⟩ := witness
  have du : d u ≠ 0 := fun e => nu (inv u hu e)
  exact cut hu du gu small

end Graver.Anchor

import Graver.Several.Transport
import Graver.Several.Propagate
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Twin Isolated Stack Generic Sharing
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {i b : Fin n}
set_option maxHeartbeats 800000

theorem normalized (h : FirstFailure n) (w : Witness B) (li : valence B i = 5)
    (q : Chart B i) {u : Velocity n} (hu : u ∈ velocities B) (one : u (loadRow q.e) = 1)
    {z : Velocity n} (hz : z ∈ velocities B) (e : Edge n) :
    z (loadRow e) = u (loadRow e) * z (loadRow q.e) := by
  have miss : ¬ (spatial n).spans B q.e := by
    intro yes
    have zero := (Submodule.mem_dualAnnihilator _).mp hu _
      ((Isolated.spans_iff (Zero.row false) _ _).mp yes)
    exact one_ne_zero (one.symm.trans zero)
  let t := z - z (loadRow q.e) • u
  have ht : t ∈ velocities B := (velocities B).sub_mem hz ((velocities B).smul_mem _ hu)
  have kill : t ∈ velocities (allEdges (Edge n)) := by
    by_contra nn
    apply detects_flex h w li t ht nn q.e miss
    simp [t,one]
  have a := (vel_iff _ _).mp kill e trivial
  simp only [t,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at a
  rw [sub_eq_zero.mp a,mul_comm]

theorem one_more {A : Family (Edge n)} {e : Edge n}
    (miss : ¬ (spatial n).spans A e) {S : Family (Edge n)} (es : S e)
    (keep : ∀ g, S g → (spatial n).spans (add A e) g) :
    spatial n (join A S) = spatial n A + 1 := by
  have sub : incl (add A e) (join A S) := by
    rintro f (hf|rfl)
    · exact .inl hf
    exact .inr es
  have top : incl (join A S) (join (add A e) S) := fun _ h => h.imp .inl id
  have hi := (spatial n).mono top
  rw [(spatial n).join_spanned (listing n) (by simp [listing]) keep] at hi
  have lo := (spatial n).mono sub
  have old := (spatial n).self_le A e
  have step := (spatial n).unit A e
  unfold Spokes.Rank.spans at miss
  omega

theorem pivot_gain (h : FirstFailure n) (w : Witness B)
    (li : valence B i = 5) (lb : valence B b = 5) (ne : i ≠ b)
    (off : b ∉ neighbors B i) (p : HasPivot B i) :
    spatial n (plus B b i) = spatial n (without B b) + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨q,k,l,pv,_⟩ := pivot_full h w li p
    obtain ⟨u,hu,pin,one⟩ := pinned_motion pv
    have miss : ¬ (spatial _).spans (without B b) q.e := by
      intro yes
      have mem := (spatial _).spans_mono (show incl (without B b) B from fun _ a => a.1) yes
      have zero := (Submodule.mem_dualAnnihilator _).mp hu _
        ((Isolated.spans_iff (Zero.row false) _ _).mp mem)
      exact one_ne_zero (one.symm.trans zero)
    refine one_more miss q.he ?_
    intro g hg
    have val : u (loadRow g) ∈ Set.range (renameField b) := by
      by_contra new
      obtain ⟨r,lin,rz,ro⟩ := extract _ _ new
      let f := (renameField b).toAddMonoidHom.comp r
      have hf (t) : f t = renameField b (r t) := rfl
      have over : LinearOver b f := by
        intro a x
        rw [hf,hf,lin,map_mul]
      obtain ⟨z,hz,test⟩ := transport h w li lb ne off pv over u hu pin
      have eq := normalized h w li q hu one hz g
      rw [test _ hg,test _ q.he,hf,hf,one,ro,rz,map_one,map_zero,mul_zero] at eq
      exact one_ne_zero eq
    have old (e) (he : onSet (neighbors B i) e) : oldPairs b e :=
      away.mpr fun t => off (inside he t)
    obtain ⟨c⟩ := buildChart h w lb
    by_contra fail
    obtain ⟨z,hz,yes⟩ := separate fail
    have sub : incl (without B b) (add (without B b) q.e) := fun _ a => .inl a
    have eq := propagate lb c (old _ q.he) (old _ hg) val
      (fun _ m => normalized h w li q hu one m g) z (vel_anti sub hz)
    rw [yes,(vel_iff _ _).mp hz q.e (.inr rfl),mul_zero] at eq
    exact one_ne_zero eq

end Graver.Several

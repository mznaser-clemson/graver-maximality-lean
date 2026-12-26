import Graver.Anchor.Trial
import Graver.Anchor.Implication
import Graver.Several.Fixed
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Stack Twin Distribution
open scoped Classical
variable {n : ℕ} {B : Family (Edge (n+1))} {S R T : Finset (Fin (n+1))} {a b j k l z : Fin (n+1)}
  {s : FieldAt n}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

namespace Lock
theorem failure (h : FirstFailure (n+1)) (w : Witness B)
    (lo : Lows B S) (ap : Apart B S) (mb : b ∈ S) (ma : a ∈ S.erase b)
    (L : Lock B a k) (pass : L.Holds (strip B (S.erase b)))
    (bad : ¬ L.Holds (strip B S)) (J : Lock B b k) :
    ∃ d : Row (n+1), Stable b d ∧ ¬ Kills (Full (pad B S J.tri) J.tri) d ∧
      (∀ u ∈ Full (pad B S J.tri) J.tri, leg b k u = 0 → leg b J.l.val u = 0 → d u = 0) ∧
      Kills (Full (W B b) J.tri) d := by
  have ab := (mem_erase.mp ma).1
  have mem := (mem_erase.mp ma).2
  have off := ap _ mem _ mb
  have nb (i) (m : i ∈ neighbors B a) : i ≠ b := fun eq => off (eq ▸ m)
  unfold Holds at bad
  push_neg at bad
  obtain ⟨v,hv,z,hz,nz⟩ := bad
  have kb := nb k L.hk
  have lb := nb _ L.l.property
  have zb := nb _ (L.sub (L.inside hz))
  have old := Several.fixed_ratio h w (lo _ mem) (lo _ mb) ab off L.site
  refine ⟨gap k L.l.val z L.s,stable_gap kb lb zb old,?_,?_,?_⟩
  · intro zero
    exact nz (L.lift mem J.site.size (padded w lo (J.disj mb ap) J.site.clique) hz
      (fun u m => pass u (vel_anti (strip_sub ma) m)) zero v hv)
  · intro u hu fk fl
    have out : b ∉ J.tri := fun m => ap _ mb _ mb (J.sub m)
    obtain ⟨r,hr,eq⟩ := restore_one mb hu J.cover out fk fl
    have rate := pass r hr z hz
    unfold pairRate at rate
    simp only [eq k kb,eq _ lb,eq z zb] at rate
    exact gap_eq.mpr rate
  · intro u hu
    have vel0 := (full_iff.mp hu).1
    rw [velocities,bars_W] at vel0
    exact (gap_rate u).mpr (PairBase.other h w (lo _ mem) (lo _ mb) ab off L.pv L.site
      (site_image h w (lo _ mem) L.pv L.site).1 (L.inside hz) _ vel0)

end Lock
end Graver.Anchor

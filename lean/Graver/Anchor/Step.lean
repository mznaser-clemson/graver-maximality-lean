import Graver.Anchor.Fail
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Stack Twin Distribution
open scoped Classical
variable {n : ℕ} {B : Family (Edge (n+1))} {S R T : Finset (Fin (n+1))} {a b j k l z : Fin (n+1)}
  {s : FieldAt n}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

theorem step (h : FirstFailure (n+1)) (w : Witness B)
    (lo : Lows B S) (ap : Apart B S) (mb : b ∈ S) (ma : a ∈ S.erase b)
    (L : Lock B a k) (pass : L.Holds (strip B (S.erase b)))
    (bad : ¬ L.Holds (strip B S)) (J : Lock B b k)
    (mj : j ∈ S.erase b) (pair : J.Holds (doubleDelete B b j)) :
    J.Holds (strip B S) := by
  obtain ⟨d,stable,fail,restore,zero⟩ := L.failure h w lo ap mb ma pass bad J
  have H := J.site
  obtain ⟨im,size⟩ := site_image h w (lo _ mb) J.pv H
  have old := own H.old H.ki H.li H.lk.symm im
  have out : b ∉ J.tri := fun m => ap _ mb _ mb (J.sub m)
  have kt : k ∉ J.tri := fun m => (mem_erase.mp (mem_erase.mp m).2).1 rfl
  have ref : J.Holds (without B b) := fun u hu => pair u (vel_anti (fun _ m => m.1) hu)
  obtain ⟨jb,mem⟩ := mem_erase.mp mj
  intro u hu z hz
  refine J.lift mb H.size (padded w lo (J.disj mb ap) H.clique) hz ref ?_ u hu
  exact rotate (pad_off mb out) H.ki H.li size out kt old stable fail restore
    (J.trial h w lo mb ap zero) (witness h w lo (J.disj mb ap) mb mem jb.symm
      (ap _ mb _ mem) J.sub size H.clique J.hk J.l.property H.lk.symm kt
      (fun v hv => pair v hv z hz)) (J.inside hz)

end Graver.Anchor

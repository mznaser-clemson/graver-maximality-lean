import Graver.Several.Twice
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Mover Twin Isolated Stack
open scoped Classical
variable {n : ℕ} {B : Family (Edge (n+1))} {i b : Fin (n+1)}
set_option maxHeartbeats 800000

theorem fixed_ratio (h : FirstFailure (n+1)) (w : Witness B)
    (li : valence B i = 5) (lb : valence B b = 5) (ne : i ≠ b) (off : b ∉ neighbors B i)
    {k l : Label B i} {s : FieldAt (n+1)}
    (site : Site (W B i) (anchors k l) i k.val l.val s) :
    s ∈ Set.range (renameField b) := by
  have nb (v : Fin (n+1)) (m : v ∈ neighbors B i) : v ≠ b := fun eq => off (eq ▸ m)
  have sub : anchors k l ⊆ remain i b := by
    intro t ht
    exact (rest_iff _).mpr ⟨((rest_iff _).mp (site.inside ht)).1,
      nb _ (mem_erase.mp (mem_erase.mp ht).2).2⟩
  have dim := four_dim h w li lb ne off sub site.size site.clique
  apply ratio (fun _ g => away.mpr g.2) (nb _ k.property) (nb _ l.property) site.lk.symm dim
  intro y hy
  obtain ⟨u,hu,pin,hk,hl⟩ := site.covers y hy
  obtain ⟨z,hz,hval⟩ := trim (k:=b) old_W hu pin
  refine ⟨⟨z,hz⟩,fun j => ?_,fun j => ?_⟩
  · exact (hval _ ((rest_iff _).mpr ⟨site.ki,nb _ k.property⟩) j).trans (congrFun hk j)
  exact (hval _ ((rest_iff _).mpr ⟨site.li,nb _ l.property⟩) j).trans (congrFun hl j)

end Graver.Several

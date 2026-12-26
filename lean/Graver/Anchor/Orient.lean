import Graver.Distribution.Anchors
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Stack Twin Distribution
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {S R T : Finset (Fin n)} {a b j k l z : Fin n}
  {s : FieldAt n}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

open Spatial Spatial.Frame

theorem reverse_pivot {q : Chart B a} {i j : Label B a}
    (pv : PivotData q i j) : PivotData q j i := by
  obtain ⟨p,pos,⟨⟨ne,tri⟩,r,nr,prop⟩,⟨u,rep,pin⟩,unique,moves⟩ := pv
  refine ⟨p,pos,⟨⟨ne.symm,fun a b aj ai bj bi => tri a b ai aj bi bj⟩,r⁻¹,inv_ne_zero nr,?_⟩,
    ⟨u,rep,fun a aj ai => pin a ai aj⟩,fun a b t => (unique a b t).symm,
    fun a aj ai => (moves a ai aj).symm⟩
  intro v vr vp
  obtain ⟨im,gen⟩ := prop v vr (fun a ai aj => vp a aj ai)
  refine ⟨?_,fun C gc m x cx st nz a aj ai => (gen C gc m x cx st nz a ai aj).symm⟩
  intro x y
  constructor
  · rintro ⟨m,hx,hy⟩
    obtain ⟨rfl,pi,pj⟩ := (im y x).mp ⟨m,hy,hx⟩
    simp [inv_smul_smul₀ nr,pi,pj]
  rintro ⟨rfl,pj,pi⟩
  obtain ⟨m,hy,hx⟩ := (im y (r⁻¹ • y)).mpr (by simp [smul_inv_smul₀ nr,pi,pj])
  exact ⟨m,hx,hy⟩

theorem orient {P : Finset (Fin n)} (sel : Selected B a P) (m : k ∈ P) :
    ∃ (q : Chart B a) (hk : k ∈ neighbors B a) (l : Label B a),
      PivotData q ⟨k,hk⟩ l := by
  rw [Selected,if_pos (pivot_at sel m)] at sel
  obtain ⟨q,i,j,pv,_,rfl⟩ := sel
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact ⟨q,i.property,j,pv⟩
  exact ⟨q,j.property,i,reverse_pivot pv⟩

end Graver.Anchor

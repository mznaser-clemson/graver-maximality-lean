import Graver.Mixed.GraphPencil
noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution Isolated
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000


variable {n : ℕ} {B F : Family (Graver.Edge (n+1))} {c w v : Fin (n+1)}
variable {E : Basis J (FieldAt (n+1)) (Col (n+1))}



theorem old_separator (hE : TetraAt E) {S : Finset (Fin (n+1))}
    (hs : S.card = 4) (off : v ∉ S) (j : Fin (n+1)) :
    ∃ f : Col (n+1) →ₗ[FieldAt (n+1)] FieldAt (n+1),
      (∀ i ∈ S, f (P i) = if i = j then 1 else 0) ∧
      ∀ i, f (E i) ∈ Set.range (renameField v) := by
  obtain ⟨b,A,r,hb,hA,hr⟩ := old_basis hE hs off
  let f := A.constr (FieldAt (n+1)) (fun i => if b i = j then (1 : FieldAt (n+1)) else 0)
  have val (i) : f (A i) = if b i = j then 1 else 0 := Basis.constr_basis _ _ _ _
  have onto : univ.image b = S := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      exact hb l
    have inj : Function.Injective b := fun i k h =>
      A.injective (by rw [hA,hA,h])
    rw [card_image_of_injective _ inj,card_univ,hs]; decide
  refine ⟨f,?_,?_⟩
  · intro i hi
    rw [← onto] at hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    rw [← hA,val]
  intro i
  refine ⟨∑ k, r i k * if b k = j then 1 else 0,?_⟩
  rw [hr]
  simp [lift,val,apply_ite (renameField v)]

theorem Pencil.no_other {s : Series B v F} (p : Pencil s E c w) (hE : TetraAt E)
    (h : FirstFailure (n+1)) (b : Witness B)
    {j : Fin (n+1)} {R : Finset (Fin (n+1))} (sel : Selected B j R) (mem : v ∈ R)
    (jc : j ≠ c) (jw : j ≠ w) (out : c ∉ neighbors B j)
    (sub : incl (onSet ((neighbors B j).erase v)) F) : False := by
  obtain ⟨t,y,ht,hv,hw,hj,hy,z,nz⟩ := mate_at h b s sel mem
  have pivot := pivot_at sel mem
  have vj := (pair_info b sel pivot).2.1 mem
  let S := (neighbors B j).erase v
  have card : S.card = 4 := by unfold S; rw [card_erase_of_mem vj,card_neighbors,pivot.1]
  have jv : j ≠ v := fun eq => off_neighbors (eq ▸ vj)
  obtain ⟨D,prev,eval⟩ := linear_lift s hE card (by simp [S]) sub ht y hy
  have dj := cancel_old s p.fresh _ (old_D hE prev jv) ((eval _).trans hj)
  obtain ⟨i,hi,iw,nonzero⟩ : ∃ i ∈ S, i ≠ w ∧ P i y ≠ 0 := by
    by_contra! all
    apply nz
    obtain ⟨T,subT,len⟩ := exists_subset_card_eq (s:=S.erase w) (n:=3)
      (by simpa [card] using (pred_card_le_card_erase (s:=S) (a:=w)))
    have outj : j ∉ T := fun g => off_neighbors (mem_erase.mp (mem_erase.mp (subT g)).2).2
    have zero : Module.Dual.eval (FieldAt (n+1)) (Generic.V (n+1)) y = 0 := by
      apply span_four (insert j T) (by rw [card_insert_of_not_mem outj,len])
      intro a ha
      rcases mem_insert.mp ha with rfl|g
      · exact hj
      exact all _ (mem_erase.mp (subT g)).2 (mem_erase.mp (subT g)).1
    exact LinearMap.congr_fun zero z
  have ic : i ≠ c := fun e => out (e ▸ (mem_erase.mp hi).2)
  have ij : i ≠ j := fun e => off_neighbors (e ▸ (mem_erase.mp hi).2)
  have iv := (mem_erase.mp hi).1
  have cv : c ≠ v := fun e => p.nz (e ▸ p.center)
  have wv : w ≠ v := fun e => p.nz (e ▸ p.mate)
  obtain ⟨f,hf,oldf⟩ := old_separator (v:=v) hE (S:={i,j,c,w})
    (by simp [ij,ic,iw,jc,jw,p.different]) (by simp [Ne.symm iv,Ne.symm jv,Ne.symm cv,Ne.symm wv]) j
  have fi := hf i (by simp)
  have fj := hf j (by simp)
  rw [if_neg ij] at fi
  rw [if_pos rfl] at fj
  let Q : Quad (n+1) := f.smulRight D
  have value (x y : Col (n+1)) : Q x y = f x • D y := rfl
  have oldQ : OldQ (renameField v) Q E (std _) := by
    intro m
    choose a ha using oldf
    obtain ⟨d,hd⟩ := prev m
    exact ⟨fun i j => a i * d j,fun i j => by rw [map_mul,ha,hd]; rfl⟩
  have kill : Q (P v) (P v) s.dir = 0 := by
    rw [value,LinearMap.smul_apply,eval,hv,smul_zero]
  have bad := p.secant hE oldQ kill ij ic iw jc jw (by rw [value,fi,zero_smul])
    (by rw [value,dj,smul_zero])
  rw [value,value,fi,fj,zero_smul,one_smul,LinearMap.zero_apply,zero_add,eval] at bad
  exact nonzero bad

end Graver.Mixed

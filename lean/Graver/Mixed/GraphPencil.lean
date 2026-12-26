import Graver.Mixed.Secant
noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution Isolated
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000


variable {n : ℕ} {B F : Family (Graver.Edge (n+1))} {c w v : Fin (n+1)}
variable {E : Basis J (FieldAt (n+1)) (Col (n+1))}


theorem mate_at (h : FirstFailure (n+1)) (b : Witness B) (s : Series B v F)
    {R : Finset (Fin (n+1))} (sel : Selected B c R) (mem : v ∈ R) :
    ∃ (w : Fin (n+1)) (y : Aug (n+1)), w ∈ (neighbors B c).erase v ∧
      P v y = 0 ∧ P w y = 0 ∧ P c y = 0 ∧
      (∀ i ∈ (neighbors B c).erase v, P i y = -pairRate i w s.u) ∧
      (∃ z : Col (n+1), z y ≠ 0) := by
  have pivot := pivot_at sel mem
  have vc := (pair_info b sel pivot).2.1 mem
  rw [Selected,if_pos pivot] at sel
  obtain ⟨q,k,l,d,_,rfl⟩ := sel
  obtain ⟨t,y,ht,hv,hw,hc,hy,van⟩ := pivot_rates d (v:=v) (by simpa using mem) s.u s.hu
  refine ⟨t,y,ht,hv,hw,hc,hy,?_⟩
  by_contra! hz
  have sub := erase_subset v (neighbors B c)
  obtain ⟨e,he,miss⟩ := no_four h b sub (by rw [card_erase_of_mem vc,card_neighbors,pivot.1])
  have no : ¬ (spatial _).spans B e :=
    fun ok => miss ((retained_one b pivot.1 (pair_old ⟨sub he.1,sub he.2⟩)).mp ok)
  have bad := van _ he.1 _ he.2 hz
  rw [pair_value] at bad
  exact detects_flex h b pivot.1 s.u s.hu s.nu e no bad

theorem makePencil (h : FirstFailure (n+1)) (b : Witness B) (s : Series B v F)
    (hE : TetraAt E) {R : Finset (Fin (n+1))} (sel : Selected B c R) (mem : v ∈ R)
    (sub : incl (onSet ((neighbors B c).erase v)) F) :
    ∃ w ∈ neighbors B c, Nonempty (Pencil s E c w) := by
  obtain ⟨t,y,ht,hv,hw,hc,hy,nz⟩ := mate_at h b s sel mem
  have pivot := pivot_at sel mem
  have vc := (pair_info b sel pivot).2.1 mem
  have card : ((neighbors B c).erase v).card = 4 := by
    rw [card_erase_of_mem vc,card_neighbors,pivot.1]
  obtain ⟨D,prev,eval⟩ := linear_lift s hE card (by simp) sub ht y hy
  have kill := (eval _).trans hv
  have nd : ∃ z, D z s.dir ≠ 0 := by simpa only [eval] using nz
  have ne : D ≠ 0 := by rintro rfl; simp at nd
  have fresh := direction hE prev card (by simp) s kill nd
  have ct : c ≠ t := fun eq => off_neighbors (eq ▸ (mem_erase.mp ht).2)
  have cv : c ≠ v := fun eq => off_neighbors (eq ▸ vc)
  refine ⟨t,(mem_erase.mp ht).2,⟨⟨D,prev,ct,?_,?_,avoid hE prev card (by simp) ne,kill,fresh⟩⟩⟩
  · exact cancel_old s fresh _ (old_D hE prev cv) ((eval _).trans hc)
  exact cancel_old s fresh _ (old_D hE prev (mem_erase.mp ht).1) ((eval _).trans hw)

theorem apart {n : ℕ} {B : Family (Graver.Edge n)} {c j v : Fin n}
    {R : Finset (Fin n)} (w : Witness B)
    (sel : Selected B c R) (mem : v ∈ R) (high : ∀ i ∈ R, 6 ≤ valence B i)
    (low : valence B j = 5) (vj : v ∈ neighbors B j) : j ∉ neighbors B c := by
  intro adj
  have pivot := pivot_at sel mem
  have vc := (pair_info w sel pivot).2.1 mem
  rw [Selected,if_pos pivot] at sel
  obtain ⟨q,k,l,⟨_,_,_,_,_,cross⟩,_,rfl⟩ := sel
  let i : Label B c := ⟨j,adj⟩
  have ik : i ≠ k := by
    intro e
    have t := high i.val (by simp [e])
    change 6 ≤ valence B j at t
    omega
  have il : i ≠ l := by
    intro e
    have t := high i.val (by simp [e])
    change 6 ≤ valence B j at t
    omega
  obtain ⟨ne,e,he,hj,hv⟩ := (One.graph_adj _ _ _).mp vj
  let a : Label B c := ⟨v,vc⟩
  have zero : q.R a i = 0 := by
    have sub : onSet (neighbors B c) e := by
      rcases hj with r|r <;> rcases hv with s|s
      · exact (ne (r.symm.trans s)).elim
      · exact ⟨r.symm ▸ adj,s.symm ▸ vc⟩
      · exact ⟨s.symm ▸ vc,r.symm ▸ adj⟩
      exact (ne (r.symm.trans s)).elim
    have z := (q.closed w pivot.1 sub).mp ((spatial _).spans_of_mem he)
    rcases hj with r|r <;> rcases hv with t|t
    · exact (ne (r.symm.trans t)).elim
    · rw [q.symm,show i = ⟨e.val.1,sub.1⟩ from Subtype.ext r.symm,
        show a = ⟨e.val.2,sub.2⟩ from Subtype.ext t.symm]; exact z
    · rw [show i = ⟨e.val.2,sub.2⟩ from Subtype.ext r.symm,
        show a = ⟨e.val.1,sub.1⟩ from Subtype.ext t.symm]; exact z
    exact (ne (r.symm.trans t)).elim
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with eq|eq
  · rw [show a = k from Subtype.ext eq] at zero
    exact (cross i ik il).1 (by rw [zero,LinearMap.zero_apply])
  rw [show a = l from Subtype.ext eq] at zero
  exact (cross i ik il).2 (by rw [zero,LinearMap.zero_apply])

end Graver.Mixed

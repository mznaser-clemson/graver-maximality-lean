import Graver.PairBase.Block
/-! # Two surviving anchors at the specified pivot -/
noncomputable section
namespace Graver.PairBase
open Spokes Complete Finset Module Bridge Mover Isolated Stack Several Sharing
open Twin (edge_rate vel_anti vel_iff)
open scoped Classical

variable {n : ℕ} {B D : Family (Edge n)} {i b v m : Fin n}
    {q : Chart B i} {k l : Label B i} {s : FieldAt n}
    {T : Finset (Fin n)} {u : Loads n}
set_option maxHeartbeats 700000


theorem distinct_cost (pv : PivotData q k l)
    {x y : Fin n} (hx : x ∈ anchors k l) (hy : y ∈ anchors k l)
    (cl : incl (onSet T) (plus B i b)) (size : T.card = 3)
    (X : ∀ u ∈ Full (plus B i b) T, test u k.val x = 0)
    (Y : ∀ u ∈ Full (plus B i b) T, test u k.val y = 0)
    (gain : spatial n (plus B i b) = spatial n (without B i) + 1) : x = y := by
  by_contra ne
  let a : Label B i := ⟨x,(anchor_info hx).2.2⟩
  let c : Label B i := ⟨y,(anchor_info hy).2.2⟩
  have onto := Star.onto pv (x:=a) (y:=c) (fun h => ne (congrArg Subtype.val h)) hx hy
  obtain ⟨z,hz,hz₁,_⟩ := onto 1 0
  obtain ⟨r,hr,hr₁,hr₂⟩ := onto 0 1
  have kx := (anchor_info hx).2.1.symm
  have ky := (anchor_info hy).2.1.symm
  obtain ⟨e,h₁,h₂⟩ := edge_pair kx
  obtain ⟨f,g₁,g₂⟩ := edge_pair ky
  change pairRate k.val x z = 1 at hz₁
  change pairRate k.val x r = 0 at hr₁
  change pairRate k.val y r = 1 at hr₂
  rw [edge_rate kx h₁ h₂] at hz₁ hr₁
  rw [edge_rate ky g₁ g₂] at hr₂
  have step := pair_missing hz (e:=e) (by rw [hz₁];exact one_ne_zero)
  have m : r ∈ velocities (add (without B i) e) := by
    rw [vel_iff]
    rintro h (h|rfl)
    · exact killEdge hr h
    exact hr₁
  have step' := pair_missing m (e:=f) (by rw [hr₂];exact one_ne_zero)
  have ex := pin_spans (e:=e) size.ge cl (fun u hu =>
    (test_eval u kx h₁ h₂).symm.trans (X u hu))
  have ey := pin_spans (e:=f) size.ge cl (fun u hu =>
    (test_eval u ky g₁ g₂).symm.trans (Y u hu))
  have ey' := (spatial n).spans_mono
    (show incl (plus B i b) (add (plus B i b) e) from fun _ h => .inl h) ey
  have le := (spatial n).mono (show incl (add (add (without B i) e) f) (add (add (plus B i b) e) f)
    from fun _ h => h.imp (fun p => p.imp Or.inl id) id)
  unfold Spokes.Rank.spans at ex ey'
  omega

theorem two {S : Finset (Fin n)} (count : S.card = 3) {P : Fin n → Prop}
    (at_most : ∀ x ∈ S, ∀ y ∈ S, ¬ P x → ¬ P y → x = y) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ P x ∧ P y := by
  have bad : (S.filter (fun x => ¬ P x)).card ≤ 1 :=
    card_le_one.mpr (fun x hx y hy => at_most x (mem_filter.mp hx).1 y
      (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have le : S ⊆ S.filter P ∪ S.filter (fun x => ¬ P x) := by
    intro x hx
    by_cases g : P x <;> simp [hx,g]
  have a := card_le_card le
  have b := card_union_le (S.filter P) (S.filter (fun x => ¬ P x))
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (S.filter P).card by omega)
  exact ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,ne,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩

theorem base (ext : Comparison.XandV) (h : FirstFailure n) (w : Witness B)
    (li : valence B i = 5) (lb : valence B b = 5) (ne : i ≠ b) (off : b ∉ neighbors B i)
    {q : Chart B i} {k l : Label B i} (pv : PivotData q k l) (pb : HasPivot B b) :
    Pair B i b k l := by
  obtain ⟨s,ns,H,im,sizeA⟩ := pivot_image h w li pv
  obtain ⟨_,j,r,pc,_⟩ := pivot_full h w lb pb
  obtain ⟨a,na,Y,_,sizeB⟩ := pivot_image h w lb pc
  have off' : i ∉ neighbors B b := fun m => off (Distribution.flip m)
  have gain := pivot_gain h w lb li ne.symm off' pb
  have cl : incl (onSet (anchors j r)) (plus B i b) :=
    fun e he => .inr ⟨(anchor_info he.1).2.2,(anchor_info he.2).2.2⟩
  have small (x) (hx : x ∈ anchors k l) (y) (hy : y ∈ anchors k l)
      (bad : ¬ Agrees B i b k l s x) (bad' : ¬ Agrees B i b k l s y) : x = y :=
    distinct_cost pv hx hy cl sizeB
      (fun _ hu => blocked ext h w li lb ne off pv H im ns sizeA Y sizeB na hx bad hu)
      (fun _ hu => blocked ext h w li lb ne off pv H im ns sizeA Y sizeB na hy bad' hu) gain
  obtain ⟨x,hx,y,hy,xy,agreeX,agreeY⟩ := two sizeA small
  let z : Label B i := ⟨x,(anchor_info hx).2.2⟩
  let d : Label B i := ⟨y,(anchor_info hy).2.2⟩
  have zd : z ≠ d := fun e => xy (congrArg Subtype.val e)
  refine ⟨z,d,s,zd,hx,hy,ns,H,?_,Star.onto pv zd hx hy⟩
  intro u hu v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact agreeX u hu
  exact agreeY u hu

end Graver.PairBase

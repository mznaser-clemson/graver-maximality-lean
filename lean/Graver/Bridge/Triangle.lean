import Graver.Bridge.Combine

/-! Identify the abstract rate triangle with a three-vertex clique
in the spatial closure of the original witness. -/
noncomputable section
namespace Graver.Bridge
open Spokes Complete Spatial Spatial.Frame Finset
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

theorem Chart.closed (q : Chart B v) (w : Witness B) (low : valence B v = 5)
    {e : Edge n} (he : onSet (neighbors B v) e) :
    (spatial n).spans B e ↔ q.R ⟨e.val.1,he.1⟩ ⟨e.val.2,he.2⟩ = 0 := by
  rw [retained_one w low (pair_old he),q.spanned _ (pair_old he)]
  constructor
  · rintro ⟨a,b⟩
    simp [R,pair_value,a,b]
  · intro hz
    obtain ⟨a,b⟩ := q.edge_values he
    rw [hz,LinearMap.zero_apply] at a b
    exact ⟨neg_eq_zero.mp a.symm,neg_eq_zero.mp b.symm⟩

theorem Chart.pivot_iff (q : Chart B v) (w : Witness B) (low : valence B v = 5) :
    HasPivot B v ↔ ∃ k l, Triangle q.R k l := by
  have size : (neighbors B v).card = 5 := card_neighbors.trans low
  constructor
  · rintro ⟨T,card,sub,closed⟩
    have two : (neighbors B v \ T).card = 2 := by
      rw [card_sdiff (show T ⊆ neighbors B v from sub),size,card]
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp two
    have ma : a ∈ neighbors B v := (mem_sdiff.mp (show a ∈ neighbors B v \ T by simp [eq])).1
    have mb : b ∈ neighbors B v := (mem_sdiff.mp (show b ∈ neighbors B v \ T by simp [eq])).1
    let k : Label B v := ⟨a,ma⟩
    let l : Label B v := ⟨b,mb⟩
    have inside (i : Label B v) (ik : i ≠ k) (il : i ≠ l) : i.val ∈ T := by
      apply Classical.byContradiction
      intro hnot
      have hi : i.val ∈ neighbors B v \ T := mem_sdiff.mpr ⟨i.property,hnot⟩
      rw [eq,mem_insert,mem_singleton] at hi
      exact hi.elim (fun e => ik (Subtype.ext e)) (fun e => il (Subtype.ext e))
    have zero (i j : Label B v) (hi : i.val ∈ T) (hj : j.val ∈ T) (lt : i.val < j.val) :
        q.R i j = 0 := by
      let e : Edge n := ⟨(i.val,j.val),lt⟩
      exact (q.closed w low (e:=e) ⟨i.property,j.property⟩).mp (closed e ⟨hi,hj⟩)
    refine ⟨k,l,fun e => ab (congrArg Subtype.val e),?_⟩
    intro i j ik il jk jl
    have hi := inside i ik il
    have hj := inside j jk jl
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact zero i j hi hj h
    · rw [Subtype.ext h,q.Rdiag]
    · rw [q.symm,zero j i hj hi h]
  · rintro ⟨k,l,ne,z⟩
    let T := ((neighbors B v).erase k.val).erase l.val
    have mem : l.val ∈ (neighbors B v).erase k.val :=
      mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm),l.property⟩
    have card : T.card = 3 := by
      rw [card_erase_of_mem mem,card_erase_of_mem k.property,size]
    have sub : T ⊆ neighbors B v := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
    refine ⟨T,card,sub,?_⟩
    intro e he
    have hp : onSet (neighbors B v) e := ⟨sub he.1,sub he.2⟩
    apply (q.closed w low hp).mpr
    have aux (i : Label B v) (hi : i.val ∈ T) : i ≠ k ∧ i ≠ l := by
      simp only [T,mem_erase] at hi
      exact ⟨fun e => hi.2.1 (congrArg Subtype.val e),fun e => hi.1 (congrArg Subtype.val e)⟩
    obtain ⟨ik,il⟩ := aux ⟨_,hp.1⟩ he.1
    obtain ⟨jk,jl⟩ := aux ⟨_,hp.2⟩ he.2
    exact z _ _ ik il jk jl

/-- Every low of a first witness, with no external geometric inputs.
The same chart is used for the rank test, the extension and the split. -/
theorem five_neighbor_classification (h : FirstFailure n) (w : Witness B)
    (low : valence B v = 5) :
    ∃ q : Chart B v, (¬ HasPivot B v ∧ Affine q) ∨
      (HasPivot B v ∧ ∃ k l, PivotData q k l) := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
    obtain ⟨q⟩ := buildChart h w low
    refine ⟨q,?_⟩
    rw [q.pivot_iff w low]
    rcases q.split h w low with left|⟨k,l,right⟩
    · exact .inl left
    · refine .inr ⟨?_,k,l,right⟩
      obtain ⟨p,hp,piv,_⟩ := right
      exact ⟨k,l,piv.1⟩

end Graver.Bridge


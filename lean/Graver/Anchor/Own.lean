import Graver.Distribution.Anchors
import Graver.PairBase.Spec
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Stack
open scoped Classical
variable {n : ℕ} {A : Family (Edge (n+1))} {T : Finset (Fin (n+1))}
  {b k l : Fin (n+1)} {s : FieldAt (n+1)}

theorem own (off : incl A (oldPairs b)) (kb : k ≠ b) (lb : l ≠ b) (ne : k ≠ l)
    (im : Image A T k l s) : s ∈ Set.range (renameField b) := by
  by_contra h
  let y : Fin 3 → FieldAt (n+1) := ![rel k l 1,-rel k l 0,0]
  have perp : rel k l ⬝ᵥ y = 0 := by simp [dotProduct,Fin.sum_univ_three,y]; ring
  obtain ⟨u,hu,hk,hl⟩ := (im (s • y) y).mpr ⟨rfl,perp⟩
  have old (j) : y j ∈ Set.range (renameField b) := by
    choose a ha using retained_pos b k kb
    choose d hd using retained_pos b l lb
    refine ⟨(![a 1 - d 1,-(a 0 - d 0),0] : Fin 3 → FieldAt n) j,?_⟩
    fin_cases j <;> simp [y,rel,ha,hd]
  obtain ⟨⟨v,vk,vl⟩,_⟩ := Several.split (U:=univ) (T:=T) (k:=k) (l:=l)
    off h y old ⟨u,hu⟩ (fun j => congrFun hk j) (fun j => congrFun hl j)
  have eq := ((im y 0).mp ⟨v.val,v.property,funext vk,funext vl⟩).1
  rw [smul_zero] at eq
  exact pos_ne ne 1 (sub_eq_zero.mp (show rel k l 1 = 0 from congrFun eq 0))

variable {m : ℕ} {B : Family (Edge m)} {a : Fin m} {c d : Label B a}
  {r : FieldAt m}

theorem site_image (h : FirstFailure m) (w : Witness B) (low : valence B a = 5)
    {q : Chart B a} (pv : PivotData q c d)
    (s0 : Site (W B a) (anchors c d) a c.val d.val r) :
    Image (W B a) (anchors c d) c.val d.val r ∧ (anchors c d).card = 3 := by
  obtain ⟨t,_,_,im,size⟩ := pivot_image h w low pv
  let z := rel c.val d.val
  let y : Fin 3 → FieldAt m := ![z 1,-z 0,0]
  have perp : z ⬝ᵥ y = 0 := by simp [dotProduct,Fin.sum_univ_three,y]; ring
  obtain ⟨u,hu,pin,hc,hd⟩ := s0.covers y perp
  have full : (functional m).symm u ∈ Full (W B a) (anchors c d) :=
    full_iff.mpr ⟨by rwa [LinearEquiv.apply_symm_apply],pin⟩
  have eq := ((im (r • y) y).mp ⟨_,full,hc,hd⟩).1
  have nz : y 0 ≠ 0 := sub_ne_zero.mpr (pos_ne s0.lk.symm 1)
  have same : r = t := mul_right_cancel₀ nz (congrFun eq 0)
  exact ⟨same.symm ▸ im,size⟩

end Graver.Anchor

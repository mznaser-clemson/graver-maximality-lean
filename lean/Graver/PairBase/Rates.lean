import Graver.PairBase.Spec
import Graver.Mover.Finish
import Graver.Several.Gain
import Graver.Star.Onto
/-! # The common ratio on both singly deleted graphs -/
noncomputable section
namespace Graver.PairBase
open Spokes Complete Finset Module Bridge Mover Isolated Stack Several Sharing
open Twin (edge_rate vel_anti vel_iff)
open scoped Classical

variable {n : ℕ} {B D : Family (Edge n)} {i b v m : Fin n}
    {q : Chart B i} {k l : Label B i} {s : FieldAt n}
    {T : Finset (Fin n)} {u : Loads n}
set_option maxHeartbeats 700000

theorem anchor_info {a : Fin n} (ha : a ∈ anchors k l) :
    a ≠ l.val ∧ a ≠ k.val ∧ a ∈ neighbors B i := by simpa [anchors] using ha

theorem test_pair (u : Loads n) (v m : Fin n) : test u v m = pairRate v m (functional n u) := by
  rw [pairRate]
  simp only [vel_eq]
  rfl

theorem old_full_iff : u ∈ Full (W B i) T ↔ u ∈ Full (without B i) T := by
  rw [full_iff,full_iff,velocities,velocities,bars_W]

theorem unpin (pv : PivotData q k l) (x y : Label B i)
    (z : Velocity n) (hz : z ∈ velocities (without B i)) :
    ∃ w ∈ Full (W B i) (anchors k l), ∀ a : Label B i,
      test w a.val x.val = pairRate a.val x.val z ∧ test w a.val y.val = pairRate a.val y.val z := by
  obtain ⟨p,hp,_,⟨r,rep,pin⟩,_⟩ := pv
  let m : Bridge.Plane n := (z (loadRow q.e),z (loadRow q.f))
  obtain ⟨w,hw,eq⟩ := replace_rep q p hp r rep m
  have agree (a b : Label B i) : pairRate a.val b.val w = pairRate a.val b.val z := by
    have e := zero_pairs _ (q.residual z hz) a b
    have ell : pairRate a.val b.val (z - q.motion m) =
        pairRate a.val b.val z - pairRate a.val b.val (q.motion m) := by
      simp only [pairRate,component,LinearMap.sub_apply,← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    change pairRate a.val b.val (z - q.motion m) = 0 at e
    rw [ell] at e
    rw [sub_eq_zero.mp e]
    apply neg_injective
    rw [← q.eval,← mixed,rep,hp,hp,Generic.P_apply,Generic.P_apply,eq,eq]
    rfl
  let d := (functional n).symm w
  have hd : d ∈ Full (W B i) (anchors k l) := by
    rw [old_full_iff,full_iff]
    refine ⟨by simp [d,hw],fun v hv => ?_⟩
    obtain ⟨vl,vk,mem⟩ := anchor_info hv
    let a : Label B i := ⟨v,mem⟩
    have zero := (eq a).trans (pin a (fun h => vk (congrArg Subtype.val h))
      (fun h => vl (congrArg Subtype.val h)) m)
    exact funext fun j => congrFun zero (some j)
  refine ⟨d,hd,fun a => ?_⟩
  rw [test_pair,test_pair,show functional n d = w from (functional n).apply_symm_apply w]
  exact ⟨agree a x,agree a y⟩

theorem one (pv : PivotData q k l) (im : Image (W B i) (anchors k l) k.val l.val s)
    {a : Fin n} (ha : a ∈ anchors k l)
    (z : Velocity n) (hz : z ∈ velocities (without B i)) :
    pairRate k.val a z = s * pairRate l.val a z := by
  let x : Label B i := ⟨a,(anchor_info ha).2.2⟩
  obtain ⟨w,hw,eq⟩ := unpin pv x x z hz
  obtain ⟨r,h⟩ := (im _ _).mp ⟨w,hw,rfl,rfl⟩
  have e := (full_iff.mp hw).2 _ ha
  change pairRate k.val x.val z = s * pairRate l.val x.val z
  rw [← (eq k).1,← (eq l).1,Mover.test,Mover.test,show vel w x.val = 0 from e,sub_zero,sub_zero,r,
    dotProduct_smul,smul_eq_mul]
  rw [rel,sub_dotProduct] at h
  rw [rel,rel,sub_dotProduct,sub_dotProduct,sub_eq_zero.mp h]

theorem other (h : FirstFailure n) (w : Witness B)
    (li : valence B i = 5) (lb : valence B b = 5) (ne : i ≠ b) (off : b ∉ neighbors B i)
    (pv : PivotData q k l) (H : Site (W B i) (anchors k l) i k.val l.val s)
    (im : Image (W B i) (anchors k l) k.val l.val s)
    {a : Fin n} (ha : a ∈ anchors k l)
    (z : Velocity n) (hz : z ∈ velocities (without B b)) :
    pairRate k.val a z = s * pairRate l.val a z := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨c⟩ := buildChart h w lb
    obtain ⟨al,ak,m⟩ := anchor_info ha
    obtain ⟨e,me,hl,he⟩ := mem_test al.symm l.property m
    obtain ⟨g,mg,hk,hg⟩ := mem_test ak.symm k.property m
    have old (j : Edge (n+1)) (t : onSet (neighbors B i) j) : oldPairs b j :=
      away.mpr (fun p => off (inside t p))
    rw [edge_rate ak.symm hk hg,edge_rate al.symm hl he]
    apply propagate lb c (old _ me) (old _ mg) (fixed_ratio h w li lb ne off H) _ z hz
    intro u hu
    rw [← edge_rate ak.symm hk hg,← edge_rate al.symm hl he]
    exact one pv im ha u (vel_anti (fun _ t => t.1) hu)

end Graver.PairBase

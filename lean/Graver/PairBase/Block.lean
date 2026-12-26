import Graver.PairBase.Bad
/-! # The kernel of the second pivot kills a bad anchor -/
noncomputable section
namespace Graver.PairBase
open Spokes Complete Finset Module Bridge Mover Isolated Stack Several Sharing
open Twin (edge_rate vel_anti vel_iff)
open scoped Classical

variable {n : ℕ} {B D : Family (Edge n)} {i b v m : Fin n}
    {q : Chart B i} {k l : Label B i} {s : FieldAt n}
    {T : Finset (Fin n)} {u : Loads n}
set_option maxHeartbeats 700000

variable {j r : Label B b} {a : FieldAt n}

theorem clique_freeze (size : (anchors j r).card = 3)
    (hp : u ∈ Full (plus B i b) (anchors j r)) {z : Fin n}
    (hz : z ∈ neighbors B b) : vel u z = 0 := by
  have pin := (full_iff.mp hp).2
  by_cases m : z ∈ anchors j r
  · exact pin z m
  let f := (equivFinOfCardEq size).symm
  let p : Option (Fin 3) → Fin n := fun q => Option.elim q z (fun h => (f h).val)
  have inj : Function.Injective p := by
    rintro (_|x) (_|y) eq
    · rfl
    · exact (m ((show (f y).val = z from eq.symm) ▸ (f y).property)).elim
    · exact (m ((show (f x).val = z from eq) ▸ (f x).property)).elim
    exact congrArg some (f.injective (Subtype.ext eq))
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (difference_det p inj)))
  rw [Matrix.mulVec_zero]
  funext x
  have ne : z ≠ (f x).val := fun e => m (e.symm ▸ (f x).property)
  obtain ⟨e,he,hz',tx⟩ := mem_test ne hz (anchor_info (f x).property).2.2
  have eq := (pinned_iff.mp hp).2 e (.inr he)
  rw [← test_eval u ne hz' tx,Mover.test,pin _ (f x).property,sub_zero] at eq
  exact eq

theorem test_sub (w p : Loads n) (t : FieldAt n) (x y : Fin n) :
    test (w - t • p) x y = test w x y - t * test p x y := by
  have val (v) : vel (w - t • p) v = vel w v - t • vel p v := rfl
  rw [Mover.test,Mover.test,Mover.test,val,val]
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

theorem coverage (h : FirstFailure n) (w : Witness B)
    (li : valence B i = 5) (lb : valence B b = 5) (ne : i ≠ b) (off : b ∉ neighbors B i)
    (pv : PivotData q k l) (H : Site (W B i) (anchors k l) i k.val l.val s)
    (im : Image (W B i) (anchors k l) k.val l.val s) (ns : s ≠ 0)
    (Y : Site (W B b) (anchors j r) b j.val r.val a) (size : (anchors j r).card = 3)
    {x : Fin n} (hx : x ∈ anchors k l) (hp : u ∈ Full (plus B i b) (anchors j r))
    (nz : test u k.val x ≠ 0)
    (y : Vec (FieldAt n)) (hy : rel j.val r.val ⬝ᵥ y = 0) :
    ∃ z ∈ Full (cut B i b k l x (anchors j r)) (anchors j r),
      vel z j.val = a • y ∧ vel z r.val = y := by
  obtain ⟨z,hz,pin,mv,mt⟩ := Y.covers y hy
  let d := (functional n).symm z
  have hd : d ∈ Full (without B b) (anchors j r) :=
    old_full_iff.mp (full_iff.mpr ⟨by simp [d,hz],pin⟩)
  have du : u ∈ Full (without B i) (anchors j r) := pinned_iff.mpr
    ⟨(pinned_iff.mp hp).1,fun e he => (pinned_iff.mp hp).2 e (.inl he)⟩
  have hu : u ∈ Full (doubleDelete B i b) (anchors j r) := old_full du
  have dv : d ∈ Full (doubleDelete B i b) (anchors j r) := by
    rw [reverse_pair];exact old_full hd
  have eu := one pv im hx _ (full_iff.mp du).1
  have ed := other h w li lb ne off pv H im hx _ (full_iff.mp hd).1
  rw [← test_pair,← test_pair] at eu ed
  let t := test d k.val x / test u k.val x
  have ok : test d k.val x - t * test u k.val x = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
  have valid : d - t • u ∈ Full (cut B i b k l x (anchors j r)) (anchors j r) := by
    rw [patch_full,test_sub,test_sub]
    refine ⟨Submodule.sub_mem _ dv (Submodule.smul_mem _ t hu),ok,?_⟩
    apply mul_left_cancel₀ ns
    linear_combination ok - ed + t * eu
  have kept (v : Fin n) (m : v ∈ neighbors B b) :
      vel (d - t • u) v = vel d v := by
    change vel d v - t • vel u v = _
    rw [clique_freeze size hp m,smul_zero,sub_zero]
  exact ⟨_,valid,(kept _ j.property).trans mv,(kept _ r.property).trans mt⟩

theorem blocked (ext : Comparison.XandV) (h : FirstFailure n) (w : Witness B)
    (li : valence B i = 5) (lb : valence B b = 5) (ne : i ≠ b) (off : b ∉ neighbors B i)
    (pv : PivotData q k l) (H : Site (W B i) (anchors k l) i k.val l.val s)
    (im : Image (W B i) (anchors k l) k.val l.val s) (ns : s ≠ 0) (sizeA : (anchors k l).card = 3)
    (Y : Site (W B b) (anchors j r) b j.val r.val a) (size : (anchors j r).card = 3) (na : a ≠ 0)
    {x : Fin n} (hx : x ∈ anchors k l) (bad : ¬ Agrees B i b k l s x)
    (hp : u ∈ Full (plus B i b) (anchors j r)) : test u k.val x = 0 := by
  by_contra nz
  let T := anchors j r
  let D := cut B i b k l x T
  have cov := coverage h w li lb ne off pv H im ns Y size hx hp nz
  have off' : i ∉ neighbors B b := fun h => off (Distribution.flip h)
  have sub : T ⊆ remain b i := fun _ t => restricted off' (anchor_info t).2.2
  have swap : remain i b = remain b i := by ext z;simp [rest_iff,and_comm]
  have edge : incl D (completeRest b i) := by
    rw [completeRest,← swap]
    exact cut_edge off (by rwa [swap]) hx
  have ge : spatial n (doubleDelete B b i) + 2 ≤ spatial n D := by
    rw [reverse_pair]
    exact cut_gain pv im sizeA hx bad
  have clique : incl (onSet T) D := fun _ he => .inl (.inr he)
  have dim := cut_dimension h w lb li ne.symm off' sub size Y.clique clique edge ge
  have mj := restricted off' j.property
  have mr := restricted off' r.property
  have scope := cut_two edge dim Y.lk.symm mj mr cov
  obtain ⟨jt,rt⟩ := scope.unpinned Y.lk.symm na
  have inside : insert j.val (insert r.val T) ⊆ remain b i :=
    insert_subset mj (insert_subset mr sub)
  have bi : b ∉ insert j.val (insert r.val T) :=
    fun t => ((rest_iff _).mp (inside t)).1 rfl
  have ii : i ∉ insert j.val (insert r.val T) :=
    fun t => ((rest_iff _).mp (inside t)).2 rfl
  have m : Smaller D T b i j.val r.val a :=
    ⟨ne.symm,fun e he => away.mpr (fun t => ((rest_iff _).mp (Complete.inside (edge e he) t)).1 rfl),
      fun _ he => restOld _ (edge _ he),clique,size,Y.lk.symm,bi,ii,jt,rt,na,scope⟩
  exact m.no_image ext h

end Graver.PairBase

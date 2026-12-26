import Graver.Mover.Forbidden
/-! # Installing the smaller test star -/
noncomputable section
namespace Graver.Mover
open Matrix Spokes Isolated Bridge Finset Module Complete
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {A : Family (Edge n)} {T S : Finset (Fin n)}
    {i k l v b : Fin n} {s : FieldAt n} {w : Loads n} {e : Edge n}

theorem Image.unpinned (h : Image A T v l s) (ne : v ≠ l) (nz : s ≠ 0) :
    v ∉ T ∧ l ∉ T := by
  let x := rel v l
  let y : Vec (FieldAt n) := Pi.single 0 (x 1) - Pi.single 1 (x 0)
  have trans : rel v l ⬝ᵥ y = 0 := by simp [y,x,dotProduct_sub,mul_comm]
  have ny : y ≠ 0 := by
    intro hz
    have g := congrFun hz 0
    simp [y,Pi.single_apply,x,rel] at g
    exact pos_ne ne 1 (sub_eq_zero.mp g)
  obtain ⟨u,hu,hv,hl⟩ := (h _ y).mpr ⟨rfl,trans⟩
  have pin := (full_iff.mp hu).2
  exact ⟨fun m => smul_ne_zero nz ny (hv.symm.trans (pin v m)),fun m => ny (hl.symm.trans (pin l m))⟩

theorem install (hw : w ∈ Full (without A k) T) (off : k ∉ T) (x : Vec (FieldAt n))
    (star : ∀ b ∈ neighbors A k, rel k b ⬝ᵥ (x - vel w b) = 0) :
    ∃ u ∈ Full A T, vel u k = x ∧ ∀ v, v ≠ k → vel u v = vel w v := by
  let u : Loads n := fun p => if p.1 = k then x p.2 else w p
  have atK : vel u k = x := by funext j;simp [vel,u]
  have keep (v) (ne : v ≠ k) : vel u v = vel w v := by funext j;simp [vel,u,ne]
  refine ⟨u,pinned_iff.mpr ⟨?_,?_⟩,atK,keep⟩
  · intro v hv j
    have m := hv.resolve_left (not_not.mpr (mem_univ _))
    have ne : v ≠ k := fun eq => off (eq ▸ m)
    exact (congrFun (keep _ ne) j).trans ((pinned_iff.mp hw).1 _ hv j)
  intro e he
  by_cases hit : touches e k
  · obtain ⟨b,ne,hb⟩ : ∃ b, k ≠ b ∧ touches e b := by
      rcases hit with h|h
      · exact ⟨e.val.2,h ▸ ne_of_lt e.property,.inr rfl⟩
      exact ⟨e.val.1,h ▸ ne_of_gt e.property,.inl rfl⟩
    rw [← test_eval u ne hit hb,test,atK,keep _ ne.symm]
    exact star _ ((One.graph_adj _ _ _).mpr ⟨ne,e,he,hit,hb⟩)
  have left : e.val.1 ≠ k := fun t => hit (.inl t)
  have right : e.val.2 ≠ k := fun t => hit (.inr t)
  rw [bar_components]
  simpa only [u,bar_components,if_neg left,if_neg right] using (pinned_iff.mp hw).2 _ ⟨he,hit⟩

namespace Bundle
variable (B : Bundle A T i k l s)

theorem all_others {D : Family (Edge n)} {R : Finset (Fin n)}
    (v : Other A k l) (old : incl D (oldPairs i)) (old' : incl D (oldPairs k))
    (cl : incl (onSet T) D) (size : T.card = 3) (off : i ∉ R) (off' : k ∉ R)
    (nz : ratio B.β B.ψ v.val l ≠ 0)
    (image : Image (patch D v.val R) T v.val l (ratio B.β B.ψ v.val l)) :
    Smaller (patch D v.val R) T i k v.val l (ratio B.β B.ψ v.val l) := by
  have vl := (mem_erase.mp v.property).1
  obtain ⟨vt,lt⟩ := image.unpinned vl nz
  obtain ⟨vi,vk⟩ := (Stack.rest_iff _).mp (B.retained v)
  have it : i ∉ T := fun m => ((Stack.rest_iff _).mp (B.H.inside m)).1 rfl
  have kt : k ∉ T := fun m => ((Stack.rest_iff _).mp (B.H.inside m)).2 rfl
  exact ⟨B.H.ki.symm,patch_old old vi off,patch_old old' vk off',fun e he => .inl (cl e he),
    size,vl,by simp [Ne.symm vi,B.H.li.symm,it],by simp [Ne.symm vk,B.H.lk.symm,kt],vt,lt,nz,image⟩

theorem exact (im : Image A T k l s) (one : B.β = 1) : B.S.Exact B.S.x := by
  intro y
  refine ⟨?_,B.restores y⟩
  rintro ⟨t,ok⟩
  have off : k ∉ T := fun m => ((Stack.rest_iff _).mp (B.H.inside m)).2 rfl
  obtain ⟨u,hu,x,keep⟩ := install (B.mix_mem y t).1 off (B.F k y) (by
    intro b hb
    have r : rel k b ⬝ᵥ (B.F k y - B.F b y) = 0 := rigid_bar _ _ _ _ _ _
    by_cases eq : b = l
    · subst b
      rw [(B.mix_mem y t).2]
      simpa [F,rigid,ratio,rel,one] using r
    let v : Other A k l := ⟨b,mem_erase.mpr ⟨eq,hb⟩⟩
    have h := ok v
    change B.S.R v (rel k l) ⬝ᵥ y + B.S.b v (rel k l) * t = 0 at h
    rw [← B.row_eval] at h
    change rel k b ⬝ᵥ (vel (B.mix y t) b - B.F b y) = 0 at h
    rw [dotProduct_sub] at r h ⊢
    linear_combination r - h)
  exact ((im _ y).mp ⟨u,hu,x,(keep l B.H.lk).trans (B.mix_mem y t).2⟩).2


theorem image_of (v : Other A k l) (h : Fixed A T k l v.val B.β B.ψ)
    (check : ∀ y : Vec (FieldAt n), (∃ w ∈ Full (patch (without A k) v.val S) T,
      vel w l = y) ↔ rel v.val l ⬝ᵥ y = 0) :
    Image (patch (without A k) v.val S) T v.val l (ratio B.β B.ψ v.val l) := by
  have eq (w) (hw : w ∈ Full (patch (without A k) v.val S) T) (y) (hl : vel w l = y) :
      vel w v.val = ratio B.β B.ψ v.val l • y := by
    rw [h _ (patch_iff.mp hw).1,hl,rigid,(check _).mp ⟨w,hw,hl⟩,zero_smul,add_zero]
  intro x y
  constructor
  · rintro ⟨w,hw,rfl,hl⟩
    exact ⟨eq w hw y hl,(check y).mp ⟨w,hw,hl⟩⟩
  rintro ⟨rfl,hy⟩
  obtain ⟨w,hw,hl⟩ := (check _).mpr hy
  exact ⟨w,hw,eq w hw y hl,hl⟩

theorem mate_image (v : Other A k l) (h : Fixed A T k l v.val B.β B.ψ) (b : B.β ≠ 1) :
    Image (patch (without A k) v.val {l}) T v.val l (ratio B.β B.ψ v.val l) := by
  have eq (w) (hw : w ∈ Full (without A k) T) :
      test w v.val l = (B.β - 1) * (rel v.val l ⬝ᵥ vel w l) := by
    rw [test,h _ hw,rigid,dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,ratio,dotProduct_comm B.ψ]
    ring
  apply B.image_of v h
  intro y
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨old,g⟩ := patch_iff.mp hw
    exact (mul_eq_zero.mp ((eq w old).symm.trans (g _ (mem_singleton_self _)))).resolve_left
      (sub_ne_zero.mpr b)
  intro hy
  obtain ⟨mem,rep⟩ := B.mix_mem y 0
  refine ⟨_,patch_iff.mpr ⟨mem,fun r hr => ?_⟩,rep⟩
  rw [mem_singleton.mp hr,eq _ mem,rep,hy,mul_zero]

theorem rim_image (v : Other A k l) (h : Fixed A T k l v.val B.β B.ψ)
    (ex : B.S.Exact (B.S.e v)) :
    Image (patch (without A k) v.val (others A k l)) T v.val l (ratio B.β B.ψ v.val l) := by
  have eq (w) (hw : w ∈ Full (without A k) T) (y) (hl : vel w l = y)
      (t) (b : Other A k l) (matchB : vel (B.mix y t) b.val = vel w b.val) :
      test w v.val b.val = -(B.S.R b (B.S.e v) ⬝ᵥ y + B.S.b b (B.S.e v) * t) := by
    have a := B.row_eval b v.val y t
    rw [matchB] at a
    rw [test,h _ hw,hl]
    change rel v.val b.val ⬝ᵥ (B.F v.val y - vel w b.val) =
      -(B.S.R b (rel v.val l) ⬝ᵥ y + B.S.b b (rel v.val l) * t)
    rw [← a]
    have r : rel v.val b.val ⬝ᵥ (B.F v.val y - B.F b.val y) = 0 := rigid_bar _ _ _ _ _ _
    simp only [dotProduct_sub] at r ⊢
    linear_combination r
  apply B.image_of v h
  intro y
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨old,g⟩ := patch_iff.mp hw
    obtain ⟨t,ht⟩ := B.split old
    refine (ex _).mp ⟨t,fun b => ?_⟩
    exact neg_eq_zero.mp ((eq w old _ rfl t b (ht b)).symm.trans (g _ b.property))
  intro hy
  obtain ⟨t,ht⟩ := (ex _).mpr hy
  obtain ⟨mem,rep⟩ := B.mix_mem y t
  refine ⟨_,patch_iff.mpr ⟨mem,fun b hb => ?_⟩,rep⟩
  exact (eq _ mem y rep t ⟨b,hb⟩ rfl).trans (by rw [ht,neg_zero])

end Bundle
end Graver.Mover

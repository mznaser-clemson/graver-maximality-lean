import Graver.Recipients.Directions

/-! Three supported labels can be killed simultaneously. Four distinct
ones, with two independent directions, preclude a fifth. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

variable [FiniteDimensional K W] [FiniteDimensional K Z]
    {P : I → Z} {U V : Finset I} {L : Z →ₗ[K] Vec K} {c : I → Vec K}
    {D : MatrixPair K Z W}

def Supported (P : I → Z) (D : MatrixPair K Z W) (i : I) : Prop :=
  ∃ p : Vec K, p ≠ 0 ∧ ∀ w, dot p (D w (P i)) = 0

omit [FiniteDimensional K Z] in
theorem kill_three (dim : finrank K W = 4) (T : Finset I) (small : T.card ≤ 3)
    (h : ∀ i ∈ T, Supported P D i) : ∃ w : W, w ≠ 0 ∧ ∀ i ∈ T, D w (P i) = 0 := by
  have each (i : T) : ∃ f : Dual K W, ∀ w, f w = 0 → D w (P i.val) = 0 := by
    obtain ⟨d,nd,act⟩ := h _ i.property
    obtain ⟨e,ne⟩ := companion nd
    exact ⟨testAt D e (P i.val),fun w z => resolve ne (act w) z⟩
  choose f hf using each
  let F := LinearMap.pi f
  have eq := F.finrank_range_add_finrank_ker
  have le := Submodule.finrank_le (LinearMap.range F)
  rw [finrank_pi,Fintype.card_coe] at le
  have nz : LinearMap.ker F ≠ ⊥ := by
    intro z
    rw [z,finrank_bot] at eq
    omega
  obtain ⟨w,m,nw⟩ := exists_mem_ne_zero_of_ne_bot nz
  exact ⟨w,nw,fun i mi => hf ⟨i,mi⟩ w (congrFun (LinearMap.mem_ker.mp m) _)⟩

namespace PairData
variable (g : PairData P U V L c D)
include g

omit [FiniteDimensional K W] in
theorem vanish (w : W) (T : Finset I) (size : T.card = 4)
    (zero : ∀ t ∈ T, D w (P t) = 0) : w = 0 := by
  apply g.detect
  exact fun z => DFunLike.congr_fun (full_columns g.dimZ g.gen size _ zero) z

omit [FiniteDimensional K W] in
theorem transfer (w : W) (T : Finset I) (size : T.card = 3)
    (zero : ∀ t ∈ T, D w (P t) = 0) {i j : I} (mi : i ∉ T) (mj : j ∉ T)
    {a b : Vec K} (ind : cross a b ≠ 0)
    (fi : dot a (D w (P i)) = 0) (fj : dot b (D w (P j)) = 0) : w = 0 := by
  have full : evalDir D b w = 0 := by
    apply full_columns g.dimZ g.gen
      (show (insert j T).card = 4 by rw [card_insert_of_not_mem mj,size])
    intro t mt
    rcases mem_insert.mp mt with rfl|m
    · exact fj
    change dot b (D w (P t)) = 0
    rw [zero _ m,dot_zero]
  apply g.vanish w (insert i T) (by rw [card_insert_of_not_mem mi,size])
  intro t mt
  rcases mem_insert.mp mt with rfl|m
  · exact resolve ind fi (DFunLike.congr_fun full _)
  exact zero _ m

theorem supported_bound (S : Finset I) (four : S.card = 4)
    (sup : ∀ i ∈ S, Supported P D i)
    (rich : ∀ p : Vec K, p ≠ 0 → ∃ i ∈ S, ∃ q : Vec K,
      cross q p ≠ 0 ∧ ∀ w, dot q (D w (P i)) = 0)
    {j : I} (hj : Supported P D j) : j ∈ S := by
  by_contra out
  obtain ⟨b,n,act⟩ := hj
  obtain ⟨i,hi,a,ind,dir⟩ := rich b n
  have three : (S.erase i).card = 3 := by rw [card_erase_of_mem hi,four]
  obtain ⟨w,nw,h⟩ := kill_three g.dim (S.erase i) three.le
    (fun _ m => sup _ (mem_erase.mp m).2)
  exact nw (g.transfer w _ three h (by simp : i ∉ S.erase i)
    (fun m => out (mem_erase.mp m).2) ind (dir w) (act w))

end PairData

namespace PairData
variable (g : PairData P U V L c D)
include g

theorem pair_rank {a b i j k : I} (ne : a ≠ b)
    (ua : a ∈ U) (ub : b ∈ U) (za : L (P a) = 0) (zb : L (P b) = 0)
    (ui : i ∈ U) (uj : j ∈ U) (vk : k ∈ V)
    (ij : cross (L (P i)) (L (P j)) ≠ 0) (ik : cross (L (P i)) (c k) ≠ 0) :
    3 ≤ finrank K (LinearMap.range ((imageAt D L (P a)).prod (imageAt D L (P b)))) := by
  have neq : i ≠ j := fun h => ij (by rw [h,cross_self])
  have ni : L (P i) ≠ 0 := fun h => ij (by simp [h,cross])
  have nj : L (P j) ≠ 0 := fun h => ij (by simp [h,cross])
  have nk : c k ≠ 0 := fun h => ik (by simp [h,cross])
  have ko := g.no_active_overlap vk nk
  have jn : j ∉ ({a,b} : Finset I) := by
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact nj za
    exact nj (by rw [mem_singleton.mp h,zb])
  have it : i ∉ ({j,a,b} : Finset I) := by
    intro h
    rcases mem_insert.mp h with h|h
    · exact neq h
    rcases mem_insert.mp h with rfl|h
    · exact ni za
    exact ni (by rw [mem_singleton.mp h,zb])
  have kt : k ∉ ({j,a,b} : Finset I) := fun h =>
    ko (insert_subset uj (insert_subset ua (singleton_subset_iff.mpr ub)) h)
  obtain ⟨r,hn⟩ := companion nj
  let H := (imageAt D L (P a)).prod (imageAt D L (P b))
  let F := (testAt D r (P j)).comp (LinearMap.ker H).subtype
  have inj : Function.Injective F := by
    intro u v eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    have f : H (u.val-v.val) = 0 := (LinearMap.ker H).sub_mem u.property v.property
    have z : dot r (D (u.val-v.val) (P j)) = 0 := by
      change F (u-v) = 0
      rw [map_sub,eq,sub_self]
    apply g.transfer _ _ (show ({j,a,b} : Finset I).card = 3 by
        rw [card_insert_of_not_mem jn,card_pair ne]) _ it kt ik
      (g.left_zero _ ui (u-v)) (g.right_zero _ vk (u-v))
    intro t ht
    rcases (show t = j ∨ t = a ∨ t = b by simpa using ht) with rfl|rfl|rfl
    · exact resolve hn (g.left_zero _ uj _) z
    · exact g.by_left _ (fun y => DFunLike.congr_fun (congrArg Prod.fst f) y)
    exact g.by_left _ (fun y => DFunLike.congr_fun (congrArg Prod.snd f) y)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_self] at bound
  have dim := H.finrank_range_add_finrank_ker
  rw [g.dim] at dim
  change 3 ≤ finrank K (LinearMap.range H)
  omega

end PairData

namespace PairData
variable (g : PairData P U V L c D)
include g

theorem select :
    ∃ T : Finset I, T.card = 3 ∧ T ⊆ V ∧ (∀ t ∈ T, c t = 0) ∧
      ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ a ∉ T ∧ b ∉ T ∧ L (P a) = 0 ∧ L (P b) = 0 ∧
       3 ≤ finrank K (LinearMap.range ((imageAt D L (P a)).prod (imageAt D L (P b)))) := by
  obtain ⟨i,hi,j,hj,ij⟩ := g.left
  obtain ⟨k,hk,l,hl,kl⟩ := g.right
  have ni : L (P i) ≠ 0 := fun h => ij (by simp [h,cross])
  have nj : L (P j) ≠ 0 := fun h => ij (by simp [h,cross])
  have nk : c k ≠ 0 := fun h => kl (by simp [h,cross])
  have nl : c l ≠ 0 := fun h => kl (by simp [h,cross])
  let S : Finset I := {i,j}
  let R : Finset I := {k,l}
  have su : S ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
  have rv : R ⊆ V := insert_subset hk (singleton_subset_iff.mpr hl)
  have s2 : S.card = 2 := card_pair (fun e => ij (by rw [e,cross_self]))
  have r2 : R.card = 2 := card_pair (fun e => kl (by rw [e,cross_self]))
  have non (t) (m : t ∈ R) : c t ≠ 0 := by
    rcases mem_insert.mp m with rfl|h
    · exact nk
    rwa [mem_singleton.mp h]
  have dis : Disjoint U R := Finset.disjoint_left.mpr fun _ t m =>
    g.no_active_overlap (rv m) (non _ m) t
  have four : (S ∪ R).card = 4 := by
    rw [card_union_of_disjoint (dis.mono_left su),s2,r2]
  have sup (t) (m : t ∈ S ∪ R) : Supported P D t := by
    rcases mem_union.mp m with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact ⟨_,ni,g.left_zero _ hi⟩
      rw [mem_singleton.mp h]
      exact ⟨_,nj,g.left_zero _ hj⟩
    exact ⟨_,non _ h,g.right_zero _ (rv h)⟩
  have rich (p : Vec K) (n : p ≠ 0) : ∃ t ∈ S ∪ R, ∃ q : Vec K,
      cross q p ≠ 0 ∧ ∀ w, dot q (D w (P t)) = 0 := by
    rcases independent_side ij p n with h|h
    · exact ⟨i,mem_union_left _ (by simp [S]),_,by rwa [cross_swap,neg_ne_zero],
        g.left_zero _ hi⟩
    exact ⟨j,mem_union_left _ (by simp [S]),_,by rwa [cross_swap,neg_ne_zero],
      g.left_zero _ hj⟩
  have use := fun t (h : Supported P D t) => g.supported_bound _ four sup rich h
  let T := V \ R
  have three : T.card = 3 := by rw [show T = V \ R from rfl,card_sdiff rv,g.five,r2]
  have tz (t) (m : t ∈ T) : c t = 0 := by
    obtain ⟨tv,tr⟩ := mem_sdiff.mp m
    by_contra bad
    have mem := use t ⟨_,bad,g.right_zero _ tv⟩
    exact g.no_active_overlap tv bad (su ((mem_union.mp mem).resolve_right tr))
  have rest (a) (m : a ∈ U \ S) : L (P a) = 0 ∧ a ∉ T := by
    obtain ⟨au,out⟩ := mem_sdiff.mp m
    have impossible (h : Supported P D a) : False :=
      Finset.disjoint_left.mp dis au ((mem_union.mp (use _ h)).resolve_left out)
    constructor
    · by_contra bad
      exact impossible ⟨_,bad,g.left_zero _ au⟩
    intro at'
    apply impossible
    refine ⟨_,ni,fun w => ?_⟩
    rw [g.agree _ au (mem_sdiff.mp at').1,tz _ at',zero_dot]
  have two : 1 < (U \ S).card := by rw [card_sdiff su,g.four,s2]; decide
  obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp two
  obtain ⟨za,at'⟩ := rest _ ma
  obtain ⟨zb,bt⟩ := rest _ mb
  have ua := (mem_sdiff.mp ma).1
  have ub := (mem_sdiff.mp mb).1
  refine ⟨T,three,sdiff_subset,tz,a,ua,b,ub,ab,at',bt,za,zb,?_⟩
  rcases independent_side ij _ nk with h|h
  · exact g.pair_rank ab ua ub za zb hi hj hk ij (by rwa [cross_swap,neg_ne_zero])
  exact g.pair_rank ab ua ub za zb hj hi hk (by rwa [cross_swap,neg_ne_zero])
    (by rwa [cross_swap,neg_ne_zero])

end PairData

end Plane
end Graver.Recipients

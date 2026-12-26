import Graver.Recipients.Geometry

/-! Directions in a two-dimensional column space. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

abbrev Vec (K : Type) := K × K

def dot (a b : Vec K) := a.1 * b.1 + a.2 * b.2
def cross (a b : Vec K) := a.1 * b.2 - a.2 * b.1

theorem dot_zero (p : Vec K) : dot p 0 = 0 := by simp [dot]
theorem zero_dot (p : Vec K) : dot 0 p = 0 := by simp [dot]
theorem cross_self (p : Vec K) : cross p p = 0 := by simp [cross,mul_comm]
theorem cross_swap (p q : Vec K) : cross p q = -cross q p := by unfold cross; ring

theorem resolve {p q x : Vec K} (ne : cross p q ≠ 0) (px : dot p x = 0) (qx : dot q x = 0) :
    x = 0 := by
  unfold dot at px qx
  unfold cross at ne
  apply Prod.ext
  · change x.1 = 0
    apply (mul_eq_zero.mp (show (p.1*q.2 - p.2*q.1)*x.1 = 0 from ?_)).resolve_left ne
    linear_combination q.2 * px - p.2 * qx
  change x.2 = 0
  apply (mul_eq_zero.mp (show (p.1*q.2 - p.2*q.1)*x.2 = 0 from ?_)).resolve_left ne
  linear_combination p.1 * qx - q.1 * px

theorem companion {p : Vec K} (hp : p ≠ 0) : ∃ q : Vec K, cross p q ≠ 0 := by
  by_cases n : p.1 = 0
  · have h : p.2 ≠ 0 := fun h => hp (Prod.ext n h)
    exact ⟨(1,0),by simp [cross,h]⟩
  exact ⟨(0,1),by simp [cross,n]⟩

theorem independent_side {p q : Vec K} (ind : cross p q ≠ 0) (r : Vec K) (n : r ≠ 0) :
    cross r p ≠ 0 ∨ cross r q ≠ 0 := by
  by_contra! h
  have z : (-r.2,r.1) = (0 : Vec K) := by
    apply resolve ind
    · unfold dot
      dsimp
      unfold cross at h
      linear_combination h.1
    unfold dot
    dsimp
    unfold cross at h
    linear_combination h.2
  exact n (Prod.ext (congrArg Prod.snd z) (neg_eq_zero.mp (congrArg Prod.fst z)))

abbrev MatrixPair (K Z W : Type) [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] := W →ₗ[K] Z →ₗ[K] Vec K

def evalDir (D : MatrixPair K Z W) (p : Vec K) : W →ₗ[K] Dual K Z where
  toFun w := {
    toFun := fun z => dot p (D w z)
    map_add' := by intro y z; simp [dot]; ring
    map_smul' := by intro t y; simp [dot]; ring }
  map_add' := by intro u v; ext; simp [dot]; ring
  map_smul' := by intro c w; ext; simp [dot]; ring

def testAt (D : MatrixPair K Z W) (p : Vec K) (z : Z) : Dual K W :=
  (evalDir D p).flip z

def imageAt (D : MatrixPair K Z W) (L : Z →ₗ[K] Vec K) (x : Z) : W →ₗ[K] Dual K Z where
  toFun w := {
    toFun := fun z => dot (L z) (D w x)
    map_add' := by intro y z; simp [dot]; ring
    map_smul' := by intro t y; simp [dot]; ring }
  map_add' := by intro u v; ext; simp [dot]; ring
  map_smul' := by intro c w; ext; simp [dot]; ring

structure PairData (P : I → Z) (U V : Finset I) (L : Z →ₗ[K] Vec K) (c : I → Vec K)
    (D : MatrixPair K Z W) : Prop where
  dimZ : finrank K Z = 4
  dim : finrank K W = 4
  four : U.card = 4
  five : V.card = 5
  gen : Generic P K
  detect : ∀ w, (∀ z, D w z = 0) → w = 0
  left : ∃ i ∈ U, ∃ j ∈ U, cross (L (P i)) (L (P j)) ≠ 0
  right : ∃ i ∈ V, ∃ j ∈ V, cross (c i) (c j) ≠ 0
  left_zero : ∀ i ∈ U, ∀ w, dot (L (P i)) (D w (P i)) = 0
  right_zero : ∀ i ∈ V, ∀ w, dot (c i) (D w (P i)) = 0
  agree : ∀ i ∈ U, i ∈ V → ∀ w z, dot (L z) (D w (P i)) = dot (c i) (D w z)

variable [FiniteDimensional K W] [FiniteDimensional K Z]
    {P : I → Z} {U V : Finset I} {L : Z →ₗ[K] Vec K} {c : I → Vec K}
    {D : MatrixPair K Z W}

namespace PairData
variable (g : PairData P U V L c D)
include g

theorem no_active_overlap {b : I} (hb : b ∈ V) (nz : c b ≠ 0) : b ∉ U := by
  intro m
  obtain ⟨j,r,ind⟩ : ∃ j ∈ V, cross (c b) (c j) ≠ 0 := by
    obtain ⟨i,hi,j,hj,h⟩ := g.right
    rcases independent_side h _ nz with a|a
    · exact ⟨i,hi,a⟩
    exact ⟨j,hj,a⟩
  have bj : b ≠ j := fun eq => ind (by rw [eq,cross_self])
  let S := LinearMap.ker (testAt D (c j) (P b))
  have dim : 3 ≤ finrank K S := scalar_kernel g.dim _
  have z (w : W) (h : w ∈ S) : D w (P b) = 0 :=
    resolve ind (g.right_zero _ hb w) h
  let F := (evalDir D (c j)).comp S.subtype
  have inj : Function.Injective F := by
    intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine g.detect _ (fun t => resolve ind ?_ ?_)
    · rw [← g.agree b m hb,z _ (S.sub_mem x.property y.property),dot_zero]
    change evalDir D (c j) (x.val-y.val) t = 0
    rw [map_sub,LinearMap.sub_apply]
    exact sub_eq_zero.mpr (DFunLike.congr_fun eq t)
  have count := annihilator_bound g.dimZ g.gen {b,j} (by simp [bj]) F inj (by
    intro w i hi
    rcases (show i = b ∨ i = j by simpa using hi) with rfl|rfl
    · exact w.property
    exact g.right_zero _ r _)
  rw [card_pair bj] at count
  omega

omit [FiniteDimensional K W] [FiniteDimensional K Z] in
theorem by_left (x : Vec K) (h : ∀ y, dot (L y) x = 0) : x = 0 := by
  obtain ⟨i,_,j,_,ind⟩ := g.left
  exact resolve ind (h _) (h _)

end PairData

end Plane
end Graver.Recipients

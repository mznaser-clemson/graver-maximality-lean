import Graver.Recipients.Support

/-! From the complementary rows to the two families of directions. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

variable {P : I → Z} {U V : Finset I} {p : I} {M : I → Row K Z W}
    {R : Submodule K (Row K Z W)} {Q : Quad K Z W} {E : Submodule K W}

structure System (P : I → Z) (U V : Finset I) (p : I)
    (E : Submodule K W) (R : Submodule K (Row K Z W))
    (Q : Quad K Z W) (M : I → Row K Z W) : Prop extends Source P U p E R Q where
  five : V.card = 5
  mem : ∀ i ∈ V, M i ∈ R
  diag' : ∀ i ∈ V, ∀ w, Q (P i) (P i) w = 2 * M i (P i) w
  agree : ∀ i ∈ U, i ∈ V → ∀ w z, Q (P i) z w = M i z w
  extend' : ∀ w (z : Dual K Z), (∀ i ∈ V, M i (P p) w = z (P i)) →
    Q (P p) (P p) w = 2 * z (P p) → w ∈ E

structure Representation (P : I → Z) (V : Finset I) (Q : Quad K Z W)
    (M : I → Row K Z W) (L : Z →ₗ[K] Vec K) (c : I → Vec K)
    (D : MatrixPair K Z W) : Prop where
  quad : ∀ x y w, Q x y w = dot (L x) (D w y) + dot (L y) (D w x)
  row : ∀ i ∈ V, ∀ w z, M i z w = dot (L (P i)) (D w z) + dot (c i) (D w z)

theorem same_line {a b w : Vec K} (nz : a ≠ 0) (det : cross a b = 0)
    (z : dot a w = 0) : dot b w = 0 := by
  unfold dot at *
  unfold cross at *
  by_cases ne : a.1 = 0
  · have n : a.2 ≠ 0 := fun h => nz (Prod.ext ne h)
    apply (mul_eq_zero.mp (show a.2 * (b.1 * w.1 + b.2 * w.2) = 0 from ?_)).resolve_left n
    linear_combination b.2*z-w.1*det
  apply (mul_eq_zero.mp (show a.1 * (b.1 * w.1 + b.2 * w.2) = 0 from ?_)).resolve_left ne
  linear_combination b.1*z+w.2*det

namespace System
variable [FiniteDimensional K W] [FiniteDimensional K Z] [CharZero K]
  (g : System P U V p E R Q M)
include g

omit [FiniteDimensional K Z] [CharZero K] in
theorem independent_c {L : Z →ₗ[K] Vec K} {c : I → Vec K} {D : MatrixPair K Z W}
    (h : Representation P V Q M L c D) :
    ∃ i ∈ V, ∃ j ∈ V, cross (c i) (c j) ≠ 0 := by
  by_contra! bad
  obtain ⟨a,ha⟩ : ∃ a : Vec K, ∀ b ∈ V, ∀ y, dot a y = 0 → dot (c b) y = 0 := by
    by_cases any : ∃ i ∈ V, c i ≠ 0
    · obtain ⟨i,hi,nz⟩ := any
      exact ⟨c i,fun j hj y => same_line nz (bad _ hi _ hj)⟩
    push_neg at any
    exact ⟨0,fun j hj y _ => by rw [any _ hj,zero_dot]⟩
  let F := testAt D a (P p)
  have sub : LinearMap.ker F ≤ E := by
    intro w hw
    apply g.extend' w (imageAt D L (P p) w)
    · intro i hi
      rw [h.row _ hi,ha _ hi _ hw,add_zero]
      rfl
    rw [h.quad,two_mul]
    rfl
  have big := scalar_kernel g.dim F
  have bound := Submodule.finrank_mono sub
  rw [g.two] at bound
  omega

theorem build : ∃ (L : Z →ₗ[K] Vec K) (c : I → Vec K) (D : MatrixPair K Z W),
    Representation P V Q M L c D ∧ PairData P U V L c D := by
  obtain ⟨r⟩ := g.toSource.reduce
  let D : MatrixPair K Z W := {
    toFun := fun w => (r.A.flip w).prod (r.B.flip w)
    map_add' := by intro u v; ext <;> simp
    map_smul' := by intro t x; ext <;> simp }
  let L := r.l.prod r.m
  have rows (i) : ∃ a b : K, i ∈ V → M i = a • r.A + b • r.B := by
    by_cases h : i ∈ V
    · obtain ⟨a,b,eq⟩ := r.rows _ (g.mem _ h)
      exact ⟨a,b,fun _ => eq⟩
    exact ⟨0,0,fun m => (h m).elim⟩
  choose a b act using rows
  let c := fun i => (a i-r.l (P i), b i-r.m (P i))
  have rep : Representation P V Q M L c D := by
    constructor
    · intro x y w
      change _ = r.l x * r.A y w + r.m x * r.B y w + (r.l y * r.A x w + r.m y * r.B x w)
      rw [r.eq]; ring
    intro i hi w z
    rw [act _ hi]
    simp [dot,L,D,c]; ring
  refine ⟨L,c,D,rep,g.dimZ,g.dim,g.four,g.five,g.gen,?_,?_,g.independent_c rep,?_,?_,?_⟩
  · intro w zero
    apply g.toSource.detect w
    intro C hc z
    obtain ⟨α,β,eq⟩ := r.rows C hc
    have av : r.A z w = 0 := congrArg Prod.fst (zero z)
    have bv : r.B z w = 0 := congrArg Prod.snd (zero z)
    rw [eq]
    simp [av,bv]
  · obtain ⟨i,hi,j,hj,ne⟩ := r.rich
    exact ⟨i,hi,j,hj,by simpa [L,cross,Minor,mul_comm] using ne⟩
  · intro i hi w
    have eq := g.diag _ hi w
    rw [rep.quad] at eq
    linear_combination eq/2
  · intro i hi w
    have eq := g.diag' _ hi w
    rw [rep.quad,rep.row _ hi] at eq
    linear_combination -eq/2
  intro i hi m w z
  have eq := g.agree i hi m w z
  rw [rep.quad,rep.row _ m] at eq
  exact add_left_cancel eq

end System

theorem change_skew {L : Z →ₗ[K] Vec K} {c : I → Vec K} {D : MatrixPair K Z W}
    (rep : Representation P V Q M L c D) (N : Quad K Z W)
    (Y : I → Row K Z W)
    (form : ∀ y z w, Q y z w = N y z w + N z y w)
    (fst : ∀ i ∈ U, ∀ z, N z (P i) = Y i z)
    (snd : ∀ i ∈ V, ∀ z w, M i z w = Y i z w + N (P i) z w)
    (w : W) :
    ∃ H : Z →ₗ[K] Dual K Z, (∀ y z, H y z = -H z y) ∧
      (∀ i ∈ U, ∀ z, Y i z w - H (P i) z = imageAt D L (P i) w z) ∧
      ∀ i ∈ V, ∀ z, Y i z w - H (P i) z = dot (c i) (D w z) := by
  let H : Z →ₗ[K] Dual K Z := {
    toFun := fun y => (N.flip y).flip w - imageAt D L y w
    map_add' := by intro x y; ext z; simp [imageAt,dot]; ring
    map_smul' := by intro a x; ext z; simp [imageAt,dot]; ring }
  have val (y z) : H y z = N z y w - dot (L z) (D w y) := rfl
  refine ⟨H,?_,?_,?_⟩
  · intro y z
    rw [val,val]
    linear_combination rep.quad y z w - form y z w
  · intro i hi z
    rw [val,fst _ hi,sub_sub_cancel]
    rfl
  intro i hi z
  rw [val]
  linear_combination rep.row _ hi w z - snd _ hi z w - rep.quad (P i) z w + form (P i) z w

end Plane
end Graver.Recipients

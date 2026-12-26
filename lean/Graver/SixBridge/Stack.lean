import Graver.SixBridge.Four
/-! # Interpolation and the two neighbor lists -/
noncomputable section
namespace Graver.SixBridge
open Spokes Complete Finset Module Bridge Generic Stack Recipients Isolated Spatial
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {G F : Family (Edge n)} {i v : Fin n} {A B : Finset (Fin n)}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


structure Data (G : Family (Edge n)) (i v : Fin n) where
  q : Four G i v
  c : Chart G i
  aff : Affine c
  iv : v ∈ neighbors G i
  four : (first G i v).card = 4
  five : (second G i v).card = 5
  a : J → Fin n
  mem : ∀ j, a j ∈ first G i v
  covers : ∀ t ∈ first G i v, ∃ j, a j = t
  base : Basis J (FieldAt n) (Col n)
  points : ∀ j, base j = P (a j)

theorem make (h : FirstFailure n) (w : Witness G)
    (li : valence G i = 5) (ai : ¬ HasPivot G i) (vi : v ∈ neighbors G i)
    (lv : valence G v = 6) : Nonempty (Data G i v) := by
  obtain ⟨q⟩ := makeFour h w li vi lv
  obtain ⟨c,cases⟩ := five_neighbor_classification h w li
  have aff := (cases.resolve_right (fun p => ai p.1)).2
  have four : (first G i v).card = 4 := by
    rw [first,card_erase_of_mem vi,card_neighbors,li]
  have five : (second G i v).card = 5 := by
    rw [second,card_erase_of_mem (reverse_neighbor vi),card_neighbors,lv]
  let f := (equivFinOfCardEq four).symm
  let a : J → Fin n := fun j => (f j).val
  obtain ⟨base,points⟩ := Generic.fourBasis (by decide) a (Subtype.val_injective.comp f.injective)
  refine ⟨⟨q,c,aff,vi,four,five,a,fun j => (f j).property,?_,base,points⟩⟩
  intro t ht
  obtain ⟨j,hj⟩ := f.surjective ⟨t,ht⟩
  exact ⟨j,congrArg Subtype.val hj⟩

theorem first_mem {a : Fin n} (ha : a ∈ first G i v) : a ∈ remain i v :=
  firstOff (a:=fun _ => a) (fun _ => ha) 0

theorem second_mem {a : Fin n} (ha : a ∈ second G i v) : a ∈ remain i v :=
  secondOff (b:=fun _ => a) (fun _ => ha) 0

namespace Data
variable (D : Data G i v)

def U (a : Fin n) : Col n →ₗ[FieldAt n] Rate (FieldAt n) (Space n) :=
  ((Module.Dual.eval (FieldAt n) (Aug n)).comp ((augment a).comp D.q.move)).flip

def N : Col n →ₗ[FieldAt n] Col n →ₗ[FieldAt n] Rate (FieldAt n) (Space n) :=
  interpolate D.base (fun j => D.U (D.a j))

def Q : Space n →ₗ[FieldAt n] Form n where
  toFun m :=
    { toFun := fun x => (polar D.N x).flip m
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        simp
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro z
        simp }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    simp

def M (b : second G i v) : Space n →ₗ[FieldAt n] DualCol n :=
  (D.U b.val + D.N (P b.val)).flip

theorem q_apply (w : Space n) (x y : Col n) :
    D.Q w x y = D.N x y w + D.N y x w := rfl

theorem m_apply (w : Space n) (b : second G i v) (x : Col n) :
    D.M b w x = D.U b.val x w + D.N (P b.val) x w := rfl

theorem rate (a b : Fin n) (w : Space n) :
    D.U b (P a) w + D.U a (P b) w = -pairRate a b (D.q.move w) := by
  change P a (augment b (D.q.move w)) + P b (augment a (D.q.move w)) = _
  rw [P_apply,P_apply]
  exact mixed _ _ _

theorem self (a : Fin n) (w : Space n) : D.U a (P a) w = 0 := by
  change P a (augment a (D.q.move w)) = 0
  rw [P_apply]
  exact Bridge.diagonal a _

theorem interp (x : Col n) {a : Fin n} (ha : a ∈ first G i v) :
    D.N x (P a) = D.U a x := by
  obtain ⟨j,rfl⟩ := D.covers a ha
  rw [← D.points j,N,interpolate_apply]

theorem aa (w : Space n) (a : Fin n) (ha : a ∈ first G i v)
    (a' : Fin n) (ha' : a' ∈ first G i v) :
    D.Q w (P a) (P a') = -pairRate a a' (D.q.move w) := by
  rw [q_apply,D.interp _ ha,D.interp _ ha',D.rate]

theorem ab (w : Space n) (a : Fin n) (ha : a ∈ first G i v)
    (b : second G i v) :
    D.M b w (P a) = -pairRate a b.val (D.q.move w) := by
  rw [m_apply,D.interp _ ha,D.rate]

theorem bb (w : Space n) (b j : second G i v) :
    pairRate b.val j.val (D.q.move w) = D.Q w (P b.val) (P j.val) -
      D.M b w (P j.val) - D.M j w (P b.val) := by
  rw [q_apply,m_apply,m_apply]
  linear_combination D.rate b.val j.val w

end Data
end Graver.SixBridge

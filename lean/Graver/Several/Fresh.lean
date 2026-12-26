import Graver.Sharing.Quadratic
import Graver.Twin.Defect
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Stack Bridge Generic Spatial Isolated Twin
open scoped Classical
variable {n : ℕ} {B : Family (Edge (n+1))} {v : Fin (n+1)}
set_option maxHeartbeats 1800000

theorem fresh (q : Chart B v) (low : valence B v = 5) : q.t ∉ Set.range (renameField v) := by
  rintro ⟨t,ht⟩
  let u := q.X + q.t • q.Y
  let D : Finset (Fin (n+1)) := {q.e.val.1,q.e.val.2}
  have sub : D ⊆ neighbors B v := by
    intro x hx
    simp only [D,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact q.he.1
    exact q.he.2
  obtain ⟨S,hD,hS,sz⟩ := exists_subsuperset_card_eq sub
    (show D.card ≤ 4 by
      have := card_insert_le q.e.val.1 {q.e.val.2}
      unfold D
      rw [card_singleton] at this
      omega) (by rw [card_neighbors,low]; decide)
  obtain ⟨b,c,lists,hb,_,cover,_⟩ := align S S sz sz
  obtain ⟨A,hA⟩ := anchorBasis lists
  let T := A.constr (FieldAt (n+1)) (fun j => augment (b j) u)
  have rep (i) (hi : i ∈ S) : T (P i) = augment i u := by
    obtain ⟨j,rfl⟩ := cover i hi
    rw [← hA]
    exact A.constr_basis _ _ _
  have eval (i j) (hi : i ∈ S) (hj : j ∈ S) :
      evalPair (dualize T) (P i) (P j) = -pairRate i j u := by
    change P i (T (P j)) + P j (T (P i)) = _
    rw [rep i hi,rep j hj,P_apply,P_apply]
    exact mixed i j u
  have old (i j : J) : evalPair (dualize T) (P (b i)) (P (b j)) ∈
      Set.range (renameField v) := by
    rw [eval _ _ (hb i) (hb j)]
    let x : Label B v := ⟨b i,hS (hb i)⟩
    let y : Label B v := ⟨b j,hS (hb j)⟩
    obtain ⟨⟨a,ha⟩,⟨d,hd⟩⟩ := q.grid x y
    have eq : u = q.motion (1,q.t) := by simp [Chart.motion,u]
    refine ⟨a + t*d,?_⟩
    rw [map_add,map_mul,ht,ha,hd,eq]
    change _ = -pairRate x.val y.val _
    rw [← q.eval,show ((1,q.t) : Plane (n+1)) = left _ + q.t • right _ by
      ext <;> simp [left,right],map_add,map_smul,smul_eq_mul]
  have lin : (P v).comp T + (Module.Dual.eval (FieldAt (n+1)) (Generic.V (n+1)) (augment v u)) = 0 := by
    apply A.ext
    intro j
    change P v (T (A j)) + A j (augment v u) = 0
    rw [hA,rep _ (hb j),P_apply,P_apply]
    have z := star_zero (hS (hb j)) q.extendsBars
    exact (mixed v (b j) u).trans (neg_eq_zero.mpr z)
  have zero : evalPair (dualize T) (P v) (P v) = 0 := by
    have z : P v (T (P v)) + P v (augment v u) = 0 := LinearMap.congr_fun lin (P v)
    have self : P v (augment v u) = 0 := by rw [P_apply]; exact Bridge.diagonal v u
    rw [self,add_zero] at z
    change P v (T (P v)) + P v (T (P v)) = _
    rw [z,add_zero]
  have off (i) : b i ≠ v := fun eq => off_neighbors (eq ▸ hS (hb i))
  have bad := Sharing.quadratic v b off A hA T old zero (P q.e.val.1) (P q.e.val.2)
  rw [eval _ _ (hD (by simp [D])) (hD (by simp [D])),pair_value] at bad
  have one : u (loadRow q.e) = 1 := by
    rw [show u = q.X + q.t • q.Y from rfl,LinearMap.add_apply,LinearMap.smul_apply,
      q.xe,q.ye,smul_zero,add_zero]
  rw [one] at bad
  exact one_ne_zero (neg_eq_zero.mp bad)

end Graver.Several

import Graver.Several.Commute
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Mover Matrix
open scoped Classical
variable {n : ℕ} {A : Family (Edge n)} {U T : Finset (Fin n)}
  {u w : Loads n} {x y : Fin n}

theorem grid_impossible (zero : Mover.bracket u w = 0)
    (ux : vel u x ≠ 0) (uy : vel u y = 0) (wx : vel w x = 0) (wy : vel w y ≠ 0)
    (rx : rel x y ⬝ᵥ vel u x = 0) (ry : rel x y ⬝ᵥ vel w y = 0) : False := by
  have eq (a : Fin n) : along u (vel w a) = along w (vel u a) :=
    funext fun j => sub_eq_zero.mp (congrFun zero (a,j))
  have ux0 : along w (vel u x) = 0 := by
    rw [← eq,wx]
    funext j; simp [along]
  have wy0 : along u (vel w y) = 0 := by
    rw [eq,uy]
    funext j; simp [along]
  have acc : along w (along u (vel u x)) = 0 := by
    have swap : along w (along u (vel u x)) = along u (along w (vel u x)) :=
      funext fun j => (commute zero _).symm
    rw [swap,ux0]
    funext j; simp [along]
  have aa : rel x y ⬝ᵥ along u (vel u x) ≠ 0 := by
    intro h
    have a := congrArg (D u) rx
    rw [D_dot,D_rel,uy,sub_zero,h,zero_add,map_zero] at a
    exact norm_ne ux a
  have bb : rel x y ⬝ᵥ along w (vel w y) ≠ 0 := by
    intro h
    have a := congrArg (D w) ry
    rw [D_dot,D_rel,wx,zero_sub,h,zero_add,neg_dotProduct,map_zero,neg_eq_zero] at a
    exact norm_ne wy a
  have ab := congrArg (D u) ry
  rw [D_dot,D_rel,uy,sub_zero,wy0,dotProduct_zero,zero_add,map_zero] at ab
  have cb := congrArg (D u) ab
  rw [D_dot,wy0,dotProduct_zero,zero_add,map_zero] at cb
  have ad := congrArg (D w) ab
  rw [D_dot,ux0,zero_dotProduct,add_zero,map_zero] at ad
  have cd := congrArg (D w) cb
  rw [D_dot,acc,zero_dotProduct,add_zero,map_zero] at cd
  exact all_four _ _ _ _ _ ux wy rx ry aa bb ab ad cb cd

theorem two_tracks (hu : u ∈ pinsAt U T A) (hw : w ∈ pinsAt U T A)
    (i j : Fin 3)
    (ax : u (x,i) = 1) (by' : w (y,j) = 1) (ay : vel u y = 0) (bx : vel w x = 0)
    (xy : ∀ z ∈ pinsAt U T A, rel x y ⬝ᵥ (vel z x - vel z y) = 0)
    (uniq : ∀ z ∈ pinsAt U T A, z (x,i) = 0 → z (y,j) = 0 → z = 0) : False := by
  have a : u (y,j) = 0 := congrFun ay j
  have b : w (x,i) = 0 := congrFun bx i
  have unit (z : Loads n) : D z 1 = 0 := by
    simpa using (D_mul z 1 1).symm
  have zero : Mover.bracket u w = 0 := by
    apply uniq _ (Mover.bracket_mem hu hw)
    · simp [Mover.bracket,unit,b,ax]
    simp [Mover.bracket,unit,a,by']
  refine grid_impossible zero ?_ ay bx ?_ ?_ ?_
  · exact fun eq => one_ne_zero (ax.symm.trans (congrFun eq i))
  · exact fun eq => one_ne_zero (by'.symm.trans (congrFun eq j))
  · simpa [ay] using xy _ hu
  simpa [bx] using xy _ hw

end Graver.Several

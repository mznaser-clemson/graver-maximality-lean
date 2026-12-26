import Graver.Several.Axes
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Mover Matrix
open scoped Classical
variable {n : ℕ} {A : Family (Edge n)} {x y k p q : Fin n} {T U : Finset (Fin n)}
set_option maxHeartbeats 800000

theorem three_pins (w : Loads n) (kp : k ≠ p) (kq : k ≠ q) (pq : p ≠ q)
    (off : y ∉ ({k,p,q} : Finset _))
    (hk : vel w k = 0) (hp : vel w p = 0) (hq : vel w q = 0)
    (tk : test w k y = 0) (tp : test w p y = 0) (tq : test w q y = 0) :
    vel w y = 0 := by
  let f : Option (Fin 3) → Fin n := fun i => Option.elim i y ![k,p,q]
  simp only [mem_insert,mem_singleton,not_or] at off
  obtain ⟨yk,yp,yq⟩ := off
  have inj : Function.Injective f := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => simp
      | some j => fin_cases j <;> simp [f,yk,yp,yq]
    | some i =>
      cases j with
      | none => fin_cases i <;> simp [f,Ne.symm yk,Ne.symm yp,Ne.symm yq]
      | some j =>
        fin_cases i <;> fin_cases j <;> simp [f,kp,kq,pq,kp.symm,kq.symm,pq.symm]
  rw [test_sym,test,hk,sub_zero] at tk
  rw [test_sym,test,hp,sub_zero] at tp
  rw [test_sym,test,hq,sub_zero] at tq
  apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (difference_det f inj)))
  rw [mulVec_zero]
  funext j
  fin_cases j
  · exact tk
  · exact tp
  exact tq

theorem tracks_from_axes (dim : finrank (FieldAt n) (pinsAt U T A) = 2)
    (rule : ∀ w ∈ pinsAt U T A, test w x y = 0)
    (ux : ∃ u ∈ pinsAt U T A, vel u y = 0 ∧ vel u x ≠ 0)
    (wy : ∃ w ∈ pinsAt U T A, vel w x = 0 ∧ vel w y ≠ 0) : False := by
  let V := pinsAt U T A
  obtain ⟨a,ha,az,an⟩ := ux
  obtain ⟨b,hb,bz,bn⟩ := wy
  obtain ⟨i,ni⟩ := Function.ne_iff.mp an
  obtain ⟨j,nj⟩ := Function.ne_iff.mp bn
  change a (x,i) ≠ 0 at ni
  change b (y,j) ≠ 0 at nj
  let u : V := ⟨(a (x,i))⁻¹ • a,V.smul_mem _ ha⟩
  let w : V := ⟨(b (y,j))⁻¹ • b,V.smul_mem _ hb⟩
  have ax : u.val (x,i) = 1 := inv_mul_cancel₀ ni
  have by' : w.val (y,j) = 1 := inv_mul_cancel₀ nj
  have ay : vel u.val y = 0 := by
    change (a (x,i))⁻¹ • vel a y = _
    rw [az,smul_zero]
  have bx : vel w.val x = 0 := by
    change (b (y,j))⁻¹ • vel b x = _
    rw [bz,smul_zero]
  let L := ((LinearMap.proj (x,i)).comp V.subtype).prod ((LinearMap.proj (y,j)).comp V.subtype)
  have ok : Function.Surjective L := by
    rintro ⟨r,s⟩
    refine ⟨r • u + s • w,?_⟩
    have p : L u = (1,0) := Prod.ext ax (congrFun ay j)
    have q : L w = (0,1) := Prod.ext (congrFun bx i) by'
    rw [map_add,map_smul,map_smul,p,q]
    simp
  have inj : Function.Injective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr ok
    rw [dim,finrank_prod,finrank_self]
  apply two_tracks u.property w.property i j ax by' ay bx rule
  intro z hz zx zy
  exact congrArg Subtype.val (inj (show L (⟨z,hz⟩ : V) = L 0 by
    rw [map_zero]; exact Prod.ext zx zy))

end Graver.Several

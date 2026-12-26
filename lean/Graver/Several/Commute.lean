import Graver.Mover.Forms
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Mover Matrix MvPolynomial
open scoped Classical
variable {n : ℕ} {A : Family (Edge n)} {U T : Finset (Fin n)}
  {u w : Loads n} {x y : Fin n}

theorem commute (h : Mover.bracket u w = 0) (z : FieldAt n) :
    D u (D w z) = D w (D u z) := by
  let f := algebraMap (Graver.Poly n) (FieldAt n)
  have poly (p : Graver.Poly n) : D u (D w (f p)) = D w (D u (f p)) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have zero (y : Loads n) : D y (f (C a)) = 0 := by
        change (pushJet y (algebraMap (Graver.Poly n) (FieldAt n) (C a))).snd = 0
        rw [push_poly]
        simp [evaluateJet]
      rw [zero,zero,map_zero,map_zero]
    | add p q a b => rw [map_add,map_add,map_add,map_add,map_add,a,b]
    | mul_X p i ih =>
      have zero : D u (w i) = D w (u i) := sub_eq_zero.mp (congrFun h i)
      rw [map_mul,show f (X i) = pos i.1 i.2 from rfl]
      simp only [D_mul,D_pos,map_add,ih]
      rw [show D u (w (i.1,i.2)) = D w (u (i.1,i.2)) from zero]
      ring
  obtain ⟨p,q,nq,rep⟩ := IsFractionRing.div_surjective (A:=Graver.Poly n) z
  have nz : f q ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp nq)
  have eq : f p = z * f q := by rw [← rep]; exact (div_mul_cancel₀ _ nz).symm
  have step := poly p
  rw [eq] at step
  simp only [D_mul,map_add,poly q] at step
  apply mul_right_cancel₀ nz
  linear_combination step

theorem square_zero (a : Triple (FieldAt n)) (h : a ⬝ᵥ a = 0) : a = 0 := by
  by_contra h'
  exact norm_ne h' h

theorem all_four (a b c d r : Triple (FieldAt n)) (na : a ≠ 0) (nb : b ≠ 0)
    (ra : r ⬝ᵥ a = 0) (rb : r ⬝ᵥ b = 0) (rc : r ⬝ᵥ c ≠ 0) (rd : r ⬝ᵥ d ≠ 0)
    (ab : a ⬝ᵥ b = 0) (ad : a ⬝ᵥ d = 0) (cb : c ⬝ᵥ b = 0) (cd : c ⬝ᵥ d = 0) :
    False := by
  have li : LinearIndependent (FieldAt n) ![a,b,c,d] := by
    apply Fintype.linearIndependent_iff.mpr
    intro f eq
    simp [Fin.sum_univ_succ] at eq
    let X := f 0 • a + f 2 • c
    let Y := f 1 • b + f 3 • d
    have tot : X + Y = 0 := by unfold X Y; rw [← eq]; abel
    have zero : X ⬝ᵥ Y = 0 := by
      simp [X,Y,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,ab,ad,cb,cd]
    have hx := square_zero X (by
      have h := congrArg (fun z => X ⬝ᵥ z) tot
      simpa [dotProduct_add,zero] using h)
    rw [hx,zero_add] at tot
    have left := congrArg (fun z => r ⬝ᵥ z) hx
    have right := congrArg (fun z => r ⬝ᵥ z) tot
    simp [X,Y,dotProduct_add,dotProduct_smul,ra,rb,rc,rd] at left right
    simp [X,Y,left,right,na,nb] at hx tot
    intro i
    fin_cases i <;> simp [left,right,hx,tot]
  have bad := li.fintype_card_le_finrank
  simp [Triple,finrank_pi] at bad

end Graver.Several

import Graver.BadLine.Arc

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

def wedge (d x : Fin 3 → FieldAt n) := d 0 * x 1 - d 1 * x 0
def lin (a b : FieldAt n) (x : Fin 3 → FieldAt n) := a * x 0 + b * x 1

theorem wedge_left (i j c : Fin n) :
    wedge (pos i - pos c) (pos i - pos j) = -bracket i j c := by
  simp only [wedge,bracket,area,Pi.sub_apply]
  ring

theorem wedge_right (i j c : Fin n) :
    wedge (pos j - pos c) (pos i - pos j) = -bracket i j c := by
  simp only [wedge,bracket,area,Pi.sub_apply]
  ring

def expression (Q : Dual n) (i c : Fin n) (x : Fin 3 → FieldAt n) :=
  Q (arc i c x)

theorem one_pin (Q : Dual n) (i c z : Fin n) (ic : z ≠ c)
    (h : Q (arc i c (pos z - pos c)) = 0) :
    ∃ a b : FieldAt n, ∀ x, expression Q i c x = wedge (pos z - pos c) x * lin a b x := by
  let F := Q.comp (put i - put c)
  exact quad_factor F _ (pos_diff ic) h

theorem two_pins (Q : Dual n) (c v l : Fin n)
    (cl : c ≠ l) (h : Q (arc v c (pos l - pos c)) = 0) :
    ∃ u w : FieldAt n, ∀ i, i ≠ c → i ≠ l → Q (edge i c) = 0 →
      Q (arc v i (pos l - pos i)) = 0 →
      ∃ r : FieldAt n, ∀ x, expression Q i c x =
        wedge (pos i - pos c) x * (lin u w x + r * wedge (pos i - pos l) x) := by
  obtain ⟨u,w,q⟩ := one_pin Q v c l cl.symm h
  refine ⟨u,w,?_⟩
  intro i ic il h₁ h₂
  obtain ⟨a,b,p⟩ := one_pin Q i c i ic h₁
  have hp : expression Q i c (pos i - pos l) = expression Q v c (pos i - pos l) := by
    have eq : arc i c (pos i - pos l) = arc v c (pos i - pos l) +
        arc i v (pos i - pos l) := by simp [arc]
    unfold expression
    rw [eq,map_add,← neg_sub (pos l) (pos i),arc_rev v i,map_neg,h₂,neg_zero,add_zero]
  rw [p,q,wedge_left,wedge_right] at hp
  have ne := neg_ne_zero.mpr (bracket_ne il ic cl.symm)
  obtain ⟨r,hr⟩ := line_factor (a:=a) (b:=b) (u:=u) (w:=w) _ (pos_diff il)
    (mul_left_cancel₀ ne hp)
  exact ⟨r,fun x => (p x).trans (congrArg (_ * ·) (hr x))⟩

def normRate (Q : Dual n) (c l i j : Fin n) :=
  Q (edge i j) / (bracket i j c * bracket i j l)

theorem diff_rate {Q : Dual n} {u w r s : FieldAt n}
    (ij : i ≠ j) (ic : i ≠ c) (jc : j ≠ c) (il : i ≠ l) (jl : j ≠ l)
    (a : ∀ x, expression Q i c x = wedge (pos i - pos c) x *
      (lin u w x + r * wedge (pos i - pos l) x))
    (b : ∀ x, expression Q j c x = wedge (pos j - pos c) x *
      (lin u w x + s * wedge (pos j - pos l) x)) :
    normRate Q c l i j = r - s := by
  have eq : Q (edge i j) = expression Q i c (pos i - pos j) -
      expression Q j c (pos i - pos j) := by simp [expression,edge,arc]
  rw [normRate,eq,a,b,wedge_left,wedge_left,wedge_right,wedge_right]
  apply (div_eq_iff (mul_ne_zero (bracket_ne ij ic jc) (bracket_ne ij il jl))).mpr
  ring

end Graver.BadLine

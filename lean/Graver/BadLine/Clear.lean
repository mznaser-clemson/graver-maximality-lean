import Graver.BadLine.Related

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

variable {T : Finset (Fin n)}

theorem goodProd (b : Graver.Edge n → Poly n) (h : ∀ e, Good T (b e))
    (s : Finset (Graver.Edge n)) : Good T (∏ e ∈ s, b e) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact unit T
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i).mul ih

theorem clear (U : Finset (Fin n)) (Q : Dual n) (e : Graver.Edge n)
    (ne : Q (row true e) ≠ 0)
    (rel : ∀ f, onSet U f → Related T (Q (row true e)) (Q (row true f)))
    (fixed : ∀ f, onSet T f → ¬ onSet U f → Q (row true f) = 0) :
    ∃ p : Graver.Edge n → Poly n, ∃ r : FieldAt n,
      (∀ f, Local T (p f)) ∧ (∀ f, p f ≠ 0 ↔ onSet U f) ∧
      (∀ f, onSet T f → r * Q (row true f) = embed n (p f)) := by
  have aux (f) : ∃ a b : Poly n, Good T a ∧ Good T b ∧
      (onSet U f → Q (row true e) * embed n a = Q (row true f) * embed n b) := by
    by_cases m : onSet U f
    · obtain ⟨a,b,y,z,g⟩ := rel f m
      exact ⟨a,b,y,z,fun _ => g⟩
    exact ⟨1,1,unit T,unit T,fun h => (m h).elim⟩
  choose a b ha hb eq using aux
  let B := ∏ f, b f
  let C := fun f => ∏ g ∈ univ.erase f, b g
  let p := fun f => if onSet U f then a f * C f else 0
  have gc (f) : Good T (a f * C f) := (ha f).mul (goodProd b hb _)
  refine ⟨p,embed n B / Q (row true e),?_,?_,?_⟩
  · intro f
    unfold p
    split
    · exact (gc f).fixed
    intro u hu z
    rw [map_zero,map_zero]
  · intro f
    unfold p
    split
    · rename_i h
      refine ⟨fun _ => h,fun _ z => (gc f).nz ?_⟩
      rw [z,map_zero]
    simp_all only [ne_eq,not_true_eq_false]
  intro f m
  by_cases u : onSet U f
  · have prod : B = b f * C f := (mul_prod_erase _ b (mem_univ f)).symm
    rw [prod,show p f = a f * C f by simp [p,u],map_mul,map_mul,div_mul_eq_mul_div]
    apply (div_eq_iff ne).mpr
    linear_combination -(embed n (C f)) * (eq f u)
  rw [fixed _ m u,mul_zero,show p f = 0 by simp [p,u],map_zero]

end Graver.BadLine

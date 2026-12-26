import Graver.Star.Spec
import Graver.Mover.Forbidden

/-! # Independence of two anchor rates in the pivot plane -/
noncomputable section
namespace Graver.Star
open Spokes Complete Finset Bridge
open scoped Classical
set_option maxHeartbeats 500000

theorem onto {n : ℕ} {B : Family (Edge n)} {a : Fin n}
    {q : Chart B a} {k l x y : Label B a} (pv : PivotData q k l)
    (ne : x ≠ y) (hx : x.val ∈ Mover.anchors k l) (hy : y.val ∈ Mover.anchors k l)
    (r t : FieldAt n) :
    ∃ u ∈ velocities (without B a), pairRate k.val x.val u = r ∧ pairRate k.val y.val u = t := by
  obtain ⟨s,ns,scope⟩ := pivot_components pv
  obtain ⟨_,_,⟨⟨kl,_⟩,_⟩,_⟩ := pv
  have lk : l.val ≠ k.val := fun h => kl (Subtype.ext h.symm)
  obtain ⟨xl,xk,_⟩ : x.val ≠ l.val ∧ x.val ≠ k.val ∧ x.val ∈ neighbors B a := by
    simpa [Mover.anchors] using hx
  obtain ⟨yl,yk,_⟩ : y.val ≠ l.val ∧ y.val ≠ k.val ∧ y.val ∈ neighbors B a := by
    simpa [Mover.anchors] using hy
  obtain ⟨w,perp,rx,ry⟩ := Mover.two_rates lk xk yk xl yl
    (fun h => ne (Subtype.ext h)) r t
  have inv : s • s⁻¹ • w = w := smul_inv_smul₀ ns _
  have zero : ∑ i, (pos k.val i - pos l.val i) * (s⁻¹ • w) i = 0 := by
    change Mover.rel k.val l.val ⬝ᵥ (s⁻¹ • w) = 0
    have neg : Mover.rel k.val l.val = -Mover.rel l.val k.val := by
      rw [Mover.rel,Mover.rel,neg_sub]
    rw [neg,neg_dotProduct,dotProduct_smul,perp,smul_zero,neg_zero]
  obtain ⟨u,hu,pin,main,_⟩ := (scope w (s⁻¹ • w)).mpr ⟨inv.symm,zero⟩
  have eval (i : Label B a) (ik : i.val ≠ k.val) (il : i.val ≠ l.val) :
      pairRate k.val i.val u = Mover.rel k.val i.val ⬝ᵥ w := by
    have z : component u i.val = 0 := by
      funext j
      exact congrFun (pin i (fun eq => ik (congrArg Subtype.val eq))
        (fun eq => il (congrArg Subtype.val eq))) (some j)
    simp only [pairRate,main,z,Pi.zero_apply,sub_zero]
    rfl
  exact ⟨u,hu,(eval _ xk xl).trans rx,(eval _ yk yl).trans ry⟩

end Graver.Star

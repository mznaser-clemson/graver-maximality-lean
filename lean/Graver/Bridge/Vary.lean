import Graver.Bridge.Barycentric

noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset Filter Topology
open Graver.Placement Divisor
variable {n : ℕ} {U X : Finset (Fin n)} {F : Family (Edge n)}
  {v : Fin n} {p : Slot n → ℝ}

abbrev PinnedSystem (U X : Finset (Fin n)) (F : Family (Edge n)) (v : Fin n) :=
  equations U (insert v X) F

abbrev Survive (p : Slot n → ℝ) (U X : Finset (Fin n)) (F : Family (Edge n)) (v : Fin n) :=
  SpaceAt p (U.erase v) X (without F v)

theorem retain {y : Three} {w : Slot n → ℝ}
    (h : w ∈ pinnedKernel (PinnedSystem U X F v) (vary p v y)) :
    w ∈ pinnedKernel (equations (U.erase v) X (without F v)) p := by
  have eq := mem_pinnedKernel.mp h
  rw [mem_pinnedKernel]
  rintro ⟨j|e,he⟩
  · change j.1 ∉ U.erase v ∨ j.1 ∈ X at he
    have h' : j.1 ∉ U ∨ j.1 ∈ insert v X := by
      simp only [mem_insert,mem_erase] at *
      tauto
    exact eq ⟨.inl j,h'⟩
  · change F e ∧ ¬ touches e v at he
    have a : e.val.1 ≠ v := fun b => he.2 (.inl b)
    have b : e.val.2 ≠ v := fun b => he.2 (.inr b)
    have hw := eq ⟨.inr e,he.1⟩
    simpa [PinnedSystem,equations,Equation.linear,vary,a,b] using hw

theorem bar_zero {y : Three} {w : Slot n → ℝ}
    (h : w ∈ pinnedKernel (PinnedSystem U X F v) (vary p v y))
    {i : Fin n} (hi : i ∈ neighbors F v) :
    ∑ k, (y k - p (i,k)) * w (i,k) = 0 := by
  obtain ⟨ne,e,he,hv,ha⟩ := (One.graph_adj _ _ _).mp hi
  have eq := mem_pinnedKernel.mp h
  have zero (k : Fin 3) : w (v,k) = 0 :=
    eq ⟨.inl (v,k),.inr (mem_insert_self _ _)⟩
  have hw := eq ⟨.inr e,he⟩
  change (Equation.distance (slots e.val.1) (slots e.val.2)).linear (vary p v y) w = 0 at hw
  rw [rate_formula,mul_eq_zero] at hw
  have old := hw.resolve_left (by norm_num)
  rcases hv with hv|hv <;> rcases ha with ha|ha
  · exact (ne (hv.symm.trans ha)).elim
  · simpa [hv,ha,vary,Ne.symm ne,zero,sum_neg_distrib] using old
  · have r (k : Fin 3) : p (i,k) - y k = -(y k - p (i,k)) := by ring
    simp [hv,ha,vary,Ne.symm ne,zero] at old
    simpa only [r,neg_mul,sum_neg_distrib,neg_eq_zero] using old
  · exact (ne (hv.symm.trans ha)).elim

def normalize (z : Vec) : Three := fun k => z k.castSucc / z 3

theorem norm_col (y : Three) : normalize (Divisor.point y) = y := by
  funext i
  fin_cases i <;> simp [normalize,Divisor.point]

theorem homogenize (z : Vec) (nz : z 3 ≠ 0) :
    z 3 • Divisor.point (normalize z) = z := by
  funext i
  fin_cases i <;> simp [Divisor.point,normalize,mul_div_cancel₀ _ nz]

theorem normalize_cont (y : Three) : ContinuousAt normalize (Divisor.point y) := by
  apply continuousAt_pi.mpr
  intro i
  exact (continuousAt_apply _ _).div (continuousAt_apply _ _) (by simp [Divisor.point])

theorem homogeneous_spokes {z : Vec} {w : Slot n → ℝ}
    (h : w ∈ pinnedKernel (PinnedSystem U X F v) (vary p v (normalize z)))
    (nz : z 3 ≠ 0) (i : Fin n) (hi : i ∈ neighbors F v) :
    ∑ k : Fin 3, (z k.castSucc - z 3 * p (i,k)) * w (i,k) = 0 := by
  have b := bar_zero h hi
  rw [← mul_zero (z 3),← b,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_assoc,mul_sub,normalize,mul_div_cancel₀ _ nz]

end Graver.Deletion

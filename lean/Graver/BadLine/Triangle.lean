import Graver.BadLine.Setup

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

namespace Setup
variable (S : Setup G A c)
include S

theorem triangle (Q : Dual n) (kill : ∀ x ∈ A.system G, Q x = 0)
    (posn : l = v ∨ l ∈ leaves G v c) (a : i ∈ leaves G v c)
    (b : j ∈ leaves G v c) (d : k ∈ leaves G v c)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    normRate Q c l i j + normRate Q c l j k + normRate Q c l k i = 0 := by
  obtain ⟨R,zero,old⟩ := S.placed_lift Q kill posn
  have cl : c ≠ l := by
    rcases posn with rfl|m
    · exact fun h => off_neighbors (h ▸ S.mem)
    exact (mem_erase.mp m).1.symm
  obtain ⟨u,w,ev⟩ := two_pins R c v l cl (zero _ (placed_spoke A l S.mem))
  have ax (x) (m : x ∈ leaves G v c) (ne : x ≠ l) :
      ∃ r : FieldAt n, ∀ y, expression R x c y = wedge (pos x - pos c) y *
        (lin u w y + r * wedge (pos x - pos l) y) :=
    ev x (mem_erase.mp m).1 ne (zero _ (fixed_edge A l (mem_erase.mp m).2 S.mem
      (fun e h => (S.law e h).mpr))) (zero _ (placed_spoke A l (mem_erase.mp m).2))
  obtain ⟨r₁,h₁⟩ := ax i a il
  obtain ⟨r₂,h₂⟩ := ax j b jl
  obtain ⟨r₃,h₃⟩ := ax k d kl
  have keep (x y) (m : x ∈ leaves G v c) (t : y ∈ leaves G v c) :
      normRate Q c l x y = normRate R c l x y := by
    have off (i) (h : i ∈ leaves G v c) : i ≠ v :=
      fun e => off_neighbors (e ▸ (mem_erase.mp h).2)
    rw [normRate,normRate,old _ (edge_off (off _ m) (off _ t))]
  have ic := (mem_erase.mp a).1
  have jc := (mem_erase.mp b).1
  have kc := (mem_erase.mp d).1
  rw [keep _ _ a b,keep _ _ b d,keep _ _ d a,diff_rate ij ic jc il jl h₁ h₂,
    diff_rate jk jc kc jl kl h₂ h₃,diff_rate ki kc ic kl il h₃ h₁]
  ring

end Setup
end Graver.BadLine

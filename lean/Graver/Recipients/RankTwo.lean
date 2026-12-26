import Graver.Recipients.Obstruction
import Graver.Recipients.Reduction
import Graver.SixBridge.Pinned

/-! Rank two is impossible on the generic graph. We apply the algebraic
reduction to the old-field stack and then use the bracket obstruction
for the pinned triangle. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 1600000
attribute [local instance] Graver.Midpoint.charZero

open SixBridge Distribution
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {G : Family (Edge n)} {i v : Fin n}

theorem obstructed (D : Data G i v)
    (w : Witness G) (low : valence G i = 5) (ai : ¬ HasPivot G i)
    (many : ¬ RankOne D.M) :
    Graver.Recipients.Plane.Obstruction Generic.P (first G i v) (second G i v) D.U := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    letI := (Isolated.renameField v).toAlgebra
    obtain ⟨A,hA⟩ := tetra_basis (n+1)
    obtain ⟨oq,om⟩ := D.old A hA
    have dimZ : finrank (FieldAt (n+1)) (Col (n+1)) = 4 := by
      rw [Module.finrank_eq_card_basis A]; decide
    have inj (r) (hr : r ∈ D.E) (zero : ∀ y z, polar D.N y z r = 0) : r = 0 := by
      apply D.faithful hr
      ext y z
      exact zero y z
    exact Graver.Recipients.Plane.assemble (S:=FieldAt n) (K:=FieldAt (n+1))
      (Z:=Col (n+1)) (W:=Space (n+1))
      Generic.P (first G i v) (second G i v) v D.N (polar D.N) D.U D.M
      dimZ (independent_cols D.four) D.four D.five (by simp [first])
      D.stack.dim D.E D.dim (fun y z m => D.q_apply m y z) (fun _ hi z => D.interp z hi)
      (fun b m z => D.m_apply m b z) D.self (fun b _ hw => D.at_row hw b)
      (fun _ hw => D.at_point hw) inj (D.triangle w low ai)
      D.extension A (Pi.basisFun _ J) (pos v) (hA v) (Generic.independent v) om oq many

theorem rank_one (D : Data G i v)
    (w : Witness G) (low : valence G i = 5) (ai : ¬ HasPivot G i) : RankOne D.M := by
  by_contra many
  obtain ⟨T,size,sub,a,ha,b,hb,ne,ta,tb,X,Y,rank,zero,reps⟩ :=
    obstructed D w low ai many
  apply D.obstruction size sub ne ha hb ta tb X Y rank zero
  intro m
  obtain ⟨K,skew,pin,rep⟩ := reps m
  obtain ⟨u,hu,read,formula⟩ := D.skew_change m K skew
  refine ⟨u,hu,read,?_,?_⟩
  · intro t ht
    funext j
    let z : Col n := LinearMap.proj j
    exact (formula t z).trans (pin t ht z)
  intro z
  rw [formula,formula]
  exact rep z

theorem graph_stack (h : FirstFailure n) (w : Witness G) (mi : i ∈ affineLows G)
    (mv : v ∈ six G (neighbors G i)) : OneStack G i v := by
  obtain ⟨low,ai⟩ := (Twin.low_iff _ _).mp mi
  obtain ⟨vi,deg⟩ := mem_filter.mp mv
  obtain ⟨D⟩ := SixBridge.make h w low ai vi deg
  exact ⟨D.Q,D.M,D.stack,rank_one D w low ai,fun _ _ eq => D.lists eq⟩

theorem six_of_formula (law : ∀ n, FlatFormula n) : Distribution.Six :=
  six_of_one_stack law fun _ h _ opt _ mi _ mv => graph_stack h opt.1 mi mv

end Graver.Recipients

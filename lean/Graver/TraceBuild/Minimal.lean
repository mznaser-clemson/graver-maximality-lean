import Graver.Boundary.Minimal
/-! # Minimize support first, then the cost of filling the boundary -/
noncomputable section
namespace Graver.TraceBuild
open Spokes Complete Finset Module Submodule Comparison FlatProof Boundary
open scoped Classical
set_option maxHeartbeats 500000
variable {n : ℕ} {S T U : Finset (Fin n)} {v c u : Fin n}
    {G F : Family (Edge n)} {e : Edge n}


theorem minimize {P : Trace T} (h : Case P G) (ok : Sound P) :
    ∃ U : Finset (Fin n), ∃ Q : Trace U, ∃ B, Minimal Q B := by
  let small (k : ℕ) := ∃ U : Finset (Fin n), ∃ Q : Trace U, ∃ B, Case Q B ∧ Sound Q ∧
    (support B U).card = k
  have start : ∃ k, small k := ⟨_,T,P,G,h,ok,rfl⟩
  let cheap (j : ℕ) := ∃ U : Finset (Fin n), ∃ Q : Trace U, ∃ B, Case Q B ∧ Sound Q ∧
    (support B U).card = Nat.find start ∧ price U B - cofactor n B = j
  have next : ∃ j, cheap j := by
    obtain ⟨U,Q,B,c,s,card⟩ := Nat.find_spec start
    exact ⟨_,U,Q,B,c,s,card,rfl⟩
  obtain ⟨U,Q,B,c,s,card,cost⟩ := Nat.find_spec next
  refine ⟨U,Q,B,⟨c,s,?_,?_⟩⟩
  · intro V F R d good
    rw [card]
    exact Nat.find_min' start ⟨V,R,F,d,good,rfl⟩
  intro V F R d good bound
  have eq : (support F V).card = Nat.find start :=
    le_antisymm (bound.trans_eq card) (Nat.find_min' start ⟨V,R,F,d,good,rfl⟩)
  have le : Nat.find next ≤ price V F - cofactor n F :=
    Nat.find_min' next ⟨V,R,F,d,good,eq,rfl⟩
  have lo : cofactor n F ≤ price V F := (cofactor n).mono (fun _ h => .inl h)
  omega

end Graver.TraceBuild

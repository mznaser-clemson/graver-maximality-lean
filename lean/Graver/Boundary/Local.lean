import Graver.Boundary.Allowed
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000
open CofactorFan hiding active
variable {P : Trace T} {A : Extra u}

variable {f : Graver.Edge n}

theorem inherit (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T)
    (eq : P.test = A.rank) (me : Allowed G u T e) (mf : onSet (neighbors G u) f)
    (no : ¬ pair G A e f) : (cofactor n).spans (add (without G u) e) f := by
  obtain ⟨l,ok,free⟩ := allowed_step c eq me
  refine transfer c m out eq (fun _ h => .inl h) ?_ free ok mf ?_
  · rintro i (h|rfl)
    · exact .inl h
    exact .inr me.1
  exact Classical.byContradiction (fun bad => no ⟨l.1,mf,A.two_iff.mpr ⟨l.2,bad⟩⟩)

theorem local_scene (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T)
    (eq : P.test = A.rank) (d : valence G u ≤ 5) :
    Nonempty (Scene G A) := by
  obtain ⟨five,_,gain,more⟩ := last_case c m out eq d
  obtain ⟨D⟩ := getFan five
  refine ⟨⟨D,gain.le,?_,avoiding c m out eq five⟩⟩
  obtain ⟨e,me⟩ := allowed_exists more
  by_contra! no
  let X := add (without G u) e
  let Y := join X (onSet (neighbors G u))
  have upper : cofactor n Y = cofactor n X :=
    (cofactor n).join_spanned (listing n) (by simp [listing])
      (fun f mf => inherit c m out eq me mf (no e f))
  have cap := clique_cost Y (show u ∉ neighbors G u from off_neighbors) (fun _ h => .inr h)
  have inc : incl G (join Y (onSet (insert u (neighbors G u)))) := by
    intro g h
    rcases (covered (B:=G) (v:=u) g h) with (t|t)|t
    · exact .inl (.inl (.inl t))
    · exact .inl (.inr t)
    exact .inr t
  have le := (cofactor n).mono inc
  have hi : cofactor n X ≤ cofactor n (without G u) + 1 := (cofactor n).unit _ _
  have := deletion_gain c.free u
  omega

end Graver.Boundary

import Graver.Boundary.Five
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
def Allowed (G : Family (Graver.Edge n)) (u : Fin n) (T : Finset (Fin n)) (e : Graver.Edge n) :=
  onSet (neighbors G u) e ∧ ¬ (cofactor n).spans (join (without G u) (onSet T)) e

theorem allowed_exists
    (gain : price T G = price T (without G u) + 4) :
    ∃ e, Allowed G u T e := by
  by_contra bad
  let K := join (without G u) (onSet T)
  let N := neighbors G u
  have cl : ∀ e, onSet N e → (cofactor n).spans K e :=
    fun e h => Classical.byContradiction (fun no => bad ⟨e,h,no⟩)
  have rank : cofactor n (join K (onSet N)) = cofactor n K :=
    (cofactor n).join_spanned (listing n) (by simp [listing]) cl
  have cap := clique_cost (join K (onSet N)) (show u ∉ N from off_neighbors) (fun _ h => .inr h)
  rw [rank] at cap
  have inc : incl (join G (onSet T)) (join (join K (onSet N)) (onSet (insert u N))) := by
    rintro e (h|h)
    · rcases (covered (B:=G) (v:=u) e h) with (t|t)|t
      · exact .inl (.inl (.inl t))
      · exact .inl (.inr t)
      exact .inr t
    exact .inl (.inl (.inr h))
  have low := (cofactor n).mono inc
  unfold price at gain
  unfold N K at *
  omega

theorem increases (m : Allowed G u T e) :
    price T (add (without G u) e) = price T (without G u) + 1 := by
  have eq : join (add (without G u) e) (onSet T) = add (join (without G u) (onSet T)) e := by
    funext f
    apply propext
    unfold join Spokes.add
    tauto
  unfold price
  rw [eq]
  have hi := (cofactor n).unit (join (without G u) (onSet T)) e
  have lo := (cofactor n).mono (show incl (join (without G u) (onSet T))
    (add (join (without G u) (onSet T)) e) from fun _ h => .inl h)
  have miss := m.2
  unfold Spokes.Rank.spans at miss
  omega

theorem allowed_step (c : Minimal P G)
    (eq : P.test = A.rank) (me : Allowed G u T e) :
    live G A e ∧ P.present (add (without G u) e) ∧
    cofactor n (add (without G u) e) = size (add (without G u) e) := by
  have prior := (P.exactCost _).mp (P.restrict
    (show incl (without G u) G from fun _ h => h.1) c.ok)
  have high := P.tariff (add (without G u) e)
  have add := A.unit (without G u) e
  have step := increases me
  rw [eq] at prior high
  refine ⟨⟨me.1,A.grows.mpr (by omega)⟩,(P.exactCost _).mpr ?_,
    free_add (deletion_free c.toCase u) (fun m => me.2 ((cofactor n).spans_mono
      (fun _ h => .inl h) m))⟩
  rw [eq]
  omega

end Graver.Boundary

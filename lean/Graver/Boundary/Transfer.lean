import Graver.Boundary.Minimal
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000
open CofactorFan

variable {P : Trace T} {A : Extra u}
theorem free_add (free : cofactor n F = size F) (miss : ¬ (cofactor n).spans F e) :
    cofactor n (add F e) = size (add F e) := by
  rw [grows (B:=F) (e:=e) (fun m => miss ((cofactor n).spans_of_mem m))]
  have lo := (cofactor n).mono (show incl F (add F e) from fun _ h => .inl h)
  have hi := (cofactor n).unit F e
  unfold Spokes.Rank.spans at miss
  omega

theorem transfer (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T)
    (eq : P.test = A.rank)
    (inc : incl (without G u) F)
    (sub : incl F (join (without G u) (onSet (neighbors G u))))
    (free : cofactor n F = size F) (ok : P.present F)
    (he : onSet (neighbors G u) e) (sp : A.spans F e) :
    (cofactor n).spans F e := by
  by_contra miss
  have next := free_add free miss
  have prior := smaller c m out inc sub free ok
  have test := (P.exactCost F).mp ok
  have hi := P.tariff (add F e)
  have lo : price T F ≤ price T (add F e) :=
    (cofactor n).mono (fun _ h => h.imp .inl id)
  have same : P.test (add F e) = P.test F := by rw [eq,A.spans_iff.mp sp]
  have lift := (P.exactCost (add F e)).mpr (by omega)
  have step := smaller c m out (fun i h => .inl (inc i h))
    (by rintro i (hi|rfl); exact sub _ hi; exact .inr he) next lift
  unfold Spokes.Rank.spans at miss
  omega

theorem fixed (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T)
    (eq : P.test = A.rank)
    (he : onSet (neighbors G u) e) (sp : A.spans (without G u) e) :
    (cofactor n).spans (without G u) e :=
  transfer c m out eq (fun _ h => h) (fun _ h => .inl h) (deletion_free c.toCase u)
    (P.restrict (fun _ h => h.1) c.ok) he sp

end Graver.Boundary

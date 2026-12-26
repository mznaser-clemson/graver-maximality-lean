import Graver.Boundary.Local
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

theorem supported_pair (c : Minimal P G) (eq : P.test = A.rank)
    (p : pair G A e f) : Allowed G u T e ∨ Allowed G u T f := by
  by_contra! no
  have m : (cofactor n).spans (join (without G u) (onSet T)) e :=
    Classical.byContradiction (fun b => no.1 ⟨p.1,b⟩)
  have l : (cofactor n).spans (join (without G u) (onSet T)) f :=
    Classical.byContradiction (fun b => no.2 ⟨p.2.1,b⟩)
  have ok : P.present (without G u) := P.restrict (fun _ h => h.1) c.ok
  have lo := (P.exactCost _).mp ok
  have sub := (cofactor n).spans_mono (show incl (join (without G u) (onSet T))
    (add (join (without G u) (onSet T)) e) from fun _ h => .inl h) l
  have le : price T (add (add (without G u) e) f) ≤
      cofactor n (add (add (join (without G u) (onSet T)) e) f) := by
    apply (cofactor n).mono
    rintro i (((h|rfl)|rfl)|h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr rfl)
    · exact .inr rfl
    exact .inl (.inl (.inr h))
  have h := p.2.2
  unfold Extra.two at h
  have lower := c.sound (add (add (without G u) e) f)
  rw [eq] at lo lower
  unfold Spokes.Rank.spans at m sub
  unfold price at lo
  omega

def Lifts (G : Family (Graver.Edge n)) (A : Extra u) (e : Graver.Edge n) :=
  ∀ h, onSet (neighbors G u) h → ¬ pair G A e h →
    (cofactor n).spans (add (without G u) e) h

structure Compatible (G : Family (Graver.Edge n)) (A : Extra u) : Prop where
  fixed : ∀ e, onSet (neighbors G u) e → A.spans (without G u) e →
    (cofactor n).spans (without G u) e
  lift : ∀ e f, pair G A e f → Lifts G A e ∨ Lifts G A f

theorem compatible (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T)
    (eq : P.test = A.rank) : Compatible G A :=
  ⟨fun _ => fixed c m out eq, fun _ _ p => (supported_pair c eq p).imp
    (fun a _ => inherit c m out eq a) (fun a _ => inherit c m out eq a)⟩

theorem empty_compatible (G : Family (Graver.Edge n)) (u : Fin n) :
    Compatible G (Extra.empty u) := by
  refine ⟨fun _ _ h => (Extra.empty_spans _ _).mp h,?_⟩
  intro e f p
  left
  intro h mh no
  rw [← Extra.empty_spans (v:=u)]
  exact Classical.byContradiction (fun bad =>
    no ⟨p.1,mh,(Extra.empty u).two_iff.mpr ⟨p.left.2,bad⟩⟩)
end Graver.Boundary

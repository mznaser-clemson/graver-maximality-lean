import Graver.Boundary.Match
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000
open CofactorFan hiding active
variable {P : Trace T} {A : Extra u}

open Zero
variable {f g : Graver.Edge n} {i : Fin n}

theorem tripod (s : Scene G A) (p : Compatible G A) :
    ∃ (i : Fin n) (e f g : Graver.Edge n), pair G A e f ∧ pair G A e g ∧
      touches e i ∧ touches f i ∧ touches g i ∧ f ≠ g ∧ Lifts G A e ∧ Lifts G A f := by
  obtain ⟨e,me,le⟩ : ∃ e, live G A e ∧ Lifts G A e := by
    obtain ⟨e,f,ef⟩ := s.base
    rcases p.lift _ _ ef with h|h
    · exact ⟨e,ef.left,h⟩
    exact ⟨f,ef.right,h⟩
  have t : touches e e.val.1 := .inl rfl
  obtain ⟨f,g,ef,eg,b,c,ne⟩ := s.both me t
  have fg := s.adjacent ef.right b c ne ⟨g,eg.right,other_hit c⟩
  rcases p.lift _ _ fg with h|h
  · exact ⟨_,e,f,g,ef,eg,t,b,c,ne,le,h⟩
  exact ⟨_,e,g,f,eg,ef,t,c,b,ne.symm,le,h⟩

theorem fifth (s : Scene G A) (ef : pair G A e f) (eg : pair G A e g)
    (a : touches e i) (b : touches f i) (c : touches g i) (ne : f ≠ g)
    {h : Graver.Edge n} (l : live G A h) (t : touches h i) : h = e ∨ h = f ∨ h = g := by
  have in4 := s.cover ef eg a b c ne ⟨h,l,other_hit t⟩
  simp only [mem_insert,mem_singleton] at in4
  rcases in4 with eq|eq|eq|eq
  · exact (other_ne t eq).elim
  · exact .inl (other_inj t a eq)
  · exact .inr (.inl (other_inj t b eq))
  exact .inr (.inr (other_inj t c eq))

end Graver.Boundary

import Graver.CofactorFan.Completion

/-! The intersection argument uses only the two local specialization
lemmas and exchange in the represented rank. -/
noncomputable section
namespace Graver.CofactorFan
open Spokes Complete Finset Comparison Zero
open scoped Classical
set_option maxHeartbeats 700000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j k : Fin n} {e f g : Graver.Edge n}
    {A : Extra v}

def live (G : Family (Graver.Edge n)) (A : Extra v) (e : Graver.Edge n) :=
  onSet (neighbors G v) e ∧ ¬ A.spans (without G v) e

def pair (G : Family (Graver.Edge n)) (A : Extra v) (e f : Graver.Edge n) :=
  onSet (neighbors G v) e ∧ onSet (neighbors G v) f ∧ A.two (without G v) e f

theorem pair.swap (p : pair G A e f) : pair G A f e := ⟨p.2.1,p.1,A.swap.mp p.2.2⟩
theorem pair.left (p : pair G A e f) : live G A e := ⟨p.1,(A.two_iff.mp p.2.2).1⟩
theorem pair.right (p : pair G A e f) : live G A f := p.swap.left
theorem pair.ne (p : pair G A e f) : e ≠ f := by
  rintro rfl
  exact (A.two_iff.mp p.2.2).2 (A.mem_add _ _)

theorem pair.parallel (p : pair G A e f) (m : live G A g) (close : ¬ pair G A e g) :
    pair G A g f :=
  ⟨m.1,p.2.1,A.of_parallel m.2 (fun t => close ⟨p.1,m.1,t⟩) p.2.2⟩

theorem identify (ne : i ≠ j) (a : touches e i) (b : touches e j)
    (c : touches f i) (d : touches f j) : e = f := by
  have u := e.property
  have w := f.property
  apply Subtype.ext
  apply Prod.ext <;> unfold touches at * <;> omega

theorem other_hit (_a : touches e i) : touches e (other i e) := by
  unfold other
  split <;> simp [touches]

theorem hit_cases (a : touches e i) (b : touches e j) (ne : i ≠ j) (c : touches e k) :
    k = i ∨ k = j := by
  unfold touches at *
  omega

theorem other_eq (a : touches e i) (b : touches e j) (ne : i ≠ j) :
    other i e = j := (hit_cases a b ne (other_hit a)).resolve_left (other_ne a)

theorem other_diff (a : touches e i) (b : touches f i) (ne : e ≠ f) :
    other i e ≠ other i f := fun eq => ne (other_inj a b eq)

theorem unique_transversal (a : touches e i) (b : touches f i) (_ne : e ≠ f)
    (out : ¬ touches g i) (h : ∃ k, touches g k ∧ touches e k)
    (l : ∃ k, touches g k ∧ touches f k) :
    touches g (other i e) ∧ touches g (other i f) := by
  obtain ⟨k,t,u⟩ := h
  obtain ⟨j,s,w⟩ := l
  rw [other_eq a u (fun e => out (e ▸ t)),other_eq b w (fun e => out (e ▸ s))]
  exact ⟨t,s⟩

structure Scene (G : Family (Graver.Edge n)) (A : Extra v) where
  fan : Fan G v
  low : A.rank G ≤ A.rank (without G v) + 4
  base : ∃ e f, pair G A e f
  away : ∀ i, ∃ e, live G A e ∧ ¬ touches e i

namespace Scene
variable (S : Scene G A)
include S

theorem meet (p : pair G A e f) : ∃ i, touches e i ∧ touches f i :=
  A.intersect S.fan S.low p.1 p.2.1 p.2.2

theorem another (p : pair G A e f) (a : touches e i) (b : touches f i) :
    ∃ g, pair G A e g ∧ touches g i ∧ g ≠ f := by
  have out : ¬ touches f (other i e) :=
    fun h => p.ne (identify (other_ne a).symm a (other_hit a) b h)
  obtain ⟨g,h,t,m,ne⟩ := A.another S.fan S.low p.1 p.2.1 p.2.2 (other_hit a) out
  have q : pair G A e g := ⟨p.1,h,t⟩
  obtain ⟨k,l,w⟩ := S.meet q
  have eq := (hit_cases a (other_hit a) (other_ne a).symm l).resolve_right (fun u => m (u ▸ w))
  exact ⟨g,q,eq ▸ w,ne⟩

theorem partner (m : live G A e) : ∃ f, pair G A e f := by
  obtain ⟨g,f,p⟩ := S.base
  by_cases h : pair G A g e
  · exact ⟨g,h.swap⟩
  exact ⟨f,p.parallel m h⟩

end Scene
end Graver.CofactorFan

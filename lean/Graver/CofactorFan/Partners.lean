import Graver.CofactorFan.Scene

noncomputable section
namespace Graver.CofactorFan.Scene
open Spokes Complete Finset Comparison Zero
open scoped Classical
set_option maxHeartbeats 700000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j k : Fin n} {e f g : Graver.Edge n}
    {A : Extra v}
variable (S : Scene G A)
include S

/-- Among live edges avoiding a given end, at most one is parallel to
the original edge, if a nonparallel edge shares that end. -/
theorem unique (p : pair G A e f) (a : touches e i) (b : touches f i)
    {h l : Graver.Edge n} (ht : live G A h) (lt : live G A l)
    (ho : ¬ touches h i) (lo : ¬ touches l i) (hp : ¬ pair G A e h) (lp : ¬ pair G A e l) :
    h = l := by
  obtain ⟨g,q,c,ne⟩ := S.another p a b
  obtain ⟨u,w⟩ := unique_transversal c b ne ho
    (S.meet (q.parallel ht hp)) (S.meet (p.parallel ht hp))
  obtain ⟨x,y⟩ := unique_transversal c b ne lo
    (S.meet (q.parallel lt lp)) (S.meet (p.parallel lt lp))
  exact identify (other_diff c b ne) u w x y

theorem opposite (p : pair G A e f) (a : touches e i) (b : touches f i) :
    ∃ g, pair G A e g ∧ ¬ touches g i := by
  by_contra no
  have par (g) (m : live G A g) (h : ¬ touches g i) : ¬ pair G A e g :=
    fun t => no ⟨g,t,h⟩
  obtain ⟨h,m,ho⟩ := S.away i
  have ph := par h m ho
  have q := (p.parallel m ph).swap
  obtain ⟨l,u,t,lo,ne⟩ := A.another S.fan S.low q.1 q.2.1 q.2.2 b ho
  have liveL : live G A l := (show pair G A f l from ⟨q.1,u,t⟩).right
  exact ne (S.unique p a b liveL m lo ho (par l liveL lo) ph)

/-- At each end of every live edge, there are at least two nonparallel
partners, all three edges distinct. -/
theorem both (m : live G A e) (a : touches e i) :
    ∃ f g, pair G A e f ∧ pair G A e g ∧ touches f i ∧ touches g i ∧ f ≠ g := by
  have one : ∃ f, pair G A e f ∧ touches f i := by
    obtain ⟨f,p⟩ := S.partner m
    obtain ⟨j,b,c⟩ := S.meet p
    by_cases same : i = j
    · exact ⟨f,p,same.symm ▸ c⟩
    obtain ⟨h,q,out⟩ := S.opposite p b c
    obtain ⟨k,u,t⟩ := S.meet q
    have eq := (hit_cases a b same u).resolve_right (fun h => out (h ▸ t))
    exact ⟨h,q,eq ▸ t⟩
  obtain ⟨f,p,b⟩ := one
  obtain ⟨g,q,c,ne⟩ := S.another p a b
  exact ⟨f,g,p,q,b,c,ne.symm⟩

end Graver.CofactorFan.Scene

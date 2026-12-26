import Graver.CofactorFan.Partners

/-! At most four labels can occur in the support of the old rates.
All pairs among those labels are live, and intersecting pairs are independent. -/
noncomputable section
namespace Graver.CofactorFan
open Spokes Complete Finset Comparison Zero
open scoped Classical
set_option maxHeartbeats 700000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j k : Fin n} {e f g : Graver.Edge n}
    {A : Extra v}

def active (G : Family (Graver.Edge n)) (A : Extra v) (i : Fin n) :=
  ∃ e, live G A e ∧ touches e i

namespace Scene
variable (S : Scene G A)
include S

theorem cover (p : pair G A e f) (q : pair G A e g)
    (a : touches e i) (b : touches f i) (c : touches g i) (ne : f ≠ g)
    (act : active G A j) :
    j ∈ ({i,other i e,other i f,other i g} : Finset _) := by
  simp only [mem_insert,mem_singleton]
  by_contra no
  simp only [not_or] at no
  have ends (h) (m : live G A h) (z : touches h j) :
      other j h = i ∨ other j h = other i e := by
    by_cases t : touches h i
    · exact .inl (other_eq z t no.1)
    by_cases w : touches h (other i e)
    · exact .inr (other_eq z w no.2.1)
    have par : ¬ pair G A e h := by
      intro r
      obtain ⟨k,x,y⟩ := S.meet r
      rcases hit_cases a (other_hit a) (other_ne a).symm x with rfl|rfl
      · exact t y
      exact w y
    obtain ⟨x,y⟩ := unique_transversal b c ne t
      (S.meet (p.parallel m par)) (S.meet (q.parallel m par))
    exact (not_or.mpr no.2.2 (hit_cases x y (other_diff b c ne) z)).elim
  obtain ⟨h,m,z⟩ := act
  obtain ⟨l,r,s,t,u,w,d⟩ := S.both m z
  have x := ends h m z
  have y := ends l s.right u
  have r' := ends r t.right w
  have n₁ := other_diff z u s.ne
  have n₂ := other_diff z w t.ne
  have n₃ := other_diff u w d
  rcases x with x|x <;> rcases y with y|y <;> rcases r' with r'|r' <;> simp_all only [ne_eq,
    not_true_eq_false,not_false_eq_true]

theorem adjacent (m : live G A e) (a : touches e i) (b : touches f i)
    (ne : e ≠ f) (act : active G A (other i f)) : pair G A e f := by
  obtain ⟨l,r,p,q,x,y,d⟩ := S.both m a
  have h := S.cover p q a x y d act
  simp only [mem_insert,mem_singleton] at h
  rcases h with h|h|h|h
  · exact (other_ne b h).elim
  · exact (ne (other_inj a b h.symm)).elim
  · exact (other_inj x b h.symm) ▸ p
  exact (other_inj y b h.symm) ▸ q

theorem full (a : active G A i) (b : active G A j) (u : touches e i) (w : touches e j)
    (ne : i ≠ j) : live G A e := by
  obtain ⟨f,m,t⟩ := a
  by_cases h : f = e
  · exact h ▸ m
  exact (S.adjacent m t u h ((other_eq u w ne).symm ▸ b)).right

theorem center : ∃ z ∈ neighbors G v, ∀ j ∈ neighbors G v, active G A j ↔ j ≠ z := by
  obtain ⟨e,t,m⟩ := S.base
  let i := e.val.1
  have a : touches e i := .inl rfl
  obtain ⟨f,g,p,q,b,c,d⟩ := S.both m.left a
  let T : Finset _ := {i,other i e,other i f,other i g}
  have eq : ∀ j, j ∈ T ↔ active G A j := by
    intro j
    refine ⟨?_,S.cover p q a b c d⟩
    simp only [T,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨e,m.left,a⟩
    · exact ⟨e,m.left,other_hit a⟩
    · exact ⟨f,p.right,other_hit b⟩
    exact ⟨g,q.right,other_hit c⟩
  have sub : T ⊆ neighbors G v := by
    intro j h
    obtain ⟨r,s,t⟩ := (eq j).mp h
    exact inside s.1 t
  have ct : T.card = 4 := by
    simp [T,(other_ne a).symm,(other_ne b).symm,(other_ne c).symm,
      other_diff a b p.ne,other_diff a c q.ne,other_diff b c d]
  have cn : (neighbors G v).card = 5 := by
    rw [← Fintype.card_coe,← Fintype.card_congr S.fan.label.toEquiv]
    rfl
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (neighbors G v \ T).card = 1 by
    rw [card_sdiff sub,ct,cn])
  have mem := mem_sdiff.mp (show z ∈ neighbors G v \ T by simp [hz])
  refine ⟨z,mem.1,?_⟩
  intro j hj
  rw [← eq]
  refine ⟨fun h e => mem.2 (e ▸ h),fun ne => ?_⟩
  apply Classical.byContradiction
  intro miss
  have h : j ∈ neighbors G v \ T := mem_sdiff.mpr ⟨hj,miss⟩
  rw [hz,mem_singleton] at h
  exact ne h

end Scene
end Graver.CofactorFan

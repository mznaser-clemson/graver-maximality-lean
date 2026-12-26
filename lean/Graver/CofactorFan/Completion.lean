import Graver.CofactorFan.MidPrice
import Graver.CofactorFan.XRule

noncomputable section
namespace Graver.CofactorFan.Extra
open Spokes Complete Finset Comparison Midpoint Zero One Submodule
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j : Fin n} {e f : Graver.Edge n}
variable (A : Extra v)

theorem completion (five : valence G v = 5) (he : onSet (neighbors G v) e)
    (hit : touches e j) (hf : onSet ((neighbors G v).erase j) f)
    (all : ∀ g, onSet ((neighbors G v).erase j) g → g ≠ f →
      A.spans (add (without G v) e) g) :
    A.rank (add (add (without G v) e) f) + 3 ≤ A.rank G := by
  let b := (neighbors G v).erase j
  let T := insert v b
  have sub : b ⊆ neighbors G v := erase_subset _ _
  have off : v ∉ b := fun h => off_neighbors (sub h)
  have jv : j ≠ v := fun h => off_neighbors (h ▸ inside he hit)
  have big : 5 ≤ T.card := by
    rw [card_insert_of_not_mem off,card_erase_of_mem (inside he hit),card_neighbors,five]
  have out : j ∉ T := by simp [T,jv,b]
  have old : ¬ touches f v := fun t => off (inside hf t)
  apply A.mid_price five he old
  rw [old_row e old]
  let r := testRow true (position v e.val.1 e.val.2)
  have inc : rows (FieldAt n) r (Spokes.erase (onSet T) f) ≤ A.placed G (center e.val.1 e.val.2) := by
    apply span_le.mpr
    rintro _ ⟨g,⟨hg,ne⟩,rfl⟩
    have m := mem_insert.mp hg.1
    have l := mem_insert.mp hg.2
    by_cases t : touches g v
    · have adj : G g := by
        rcases t with h|h
        · exact FlatProof.join_edge (h ▸ g.property.ne : v ≠ g.val.2) (.inl h) (.inr rfl)
            (sub (l.resolve_left (fun u => g.property.ne (h.trans u.symm))))
        exact FlatProof.join_edge (h ▸ g.property.ne.symm : v ≠ g.val.1) (.inr h) (.inl rfl)
          (sub (m.resolve_left (fun u => g.property.ne (u.trans h.symm))))
      exact mem_sup_right (subset_span ⟨g,adj,rfl⟩)
    have inb : onSet b g :=
      ⟨m.resolve_left (fun h => t (.inl h)),l.resolve_left (fun h => t (.inr h))⟩
    have h := A.contains_old he (all g inb ne)
    rw [old_row e t] at h
    exact h
  exact inc (omit_end big out hit ⟨mem_insert_of_mem hf.1,mem_insert_of_mem hf.2⟩)

/-- After contraction of an independent pair e, the graph on the remaining
four labels cannot have exactly one live pair, for either omitted end of e. -/
theorem another (D : Fan G v) (low : A.rank G ≤ A.rank (without G v) + 4)
    (he : onSet (neighbors G v) e) (hf : onSet (neighbors G v) f)
    (t : A.two (without G v) e f) (hit : touches e j) (miss : ¬ touches f j) :
    ∃ g, onSet (neighbors G v) g ∧ A.two (without G v) e g ∧ ¬ touches g j ∧ g ≠ f := by
  have five : valence G v = 5 := by
    rw [← card_neighbors,← Fintype.card_coe,← Fintype.card_congr D.label.toEquiv]
    rfl
  have rem : onSet ((neighbors G v).erase j) f :=
    ⟨mem_erase.mpr ⟨fun h => miss (.inl h),hf.1⟩,mem_erase.mpr ⟨fun h => miss (.inr h),hf.2⟩⟩
  by_contra no
  have h := A.completion five he hit rem (by
    intro g hg ne
    by_contra bad
    exact no ⟨g,⟨(mem_erase.mp hg.1).2,(mem_erase.mp hg.2).2⟩,
      A.two_iff.mpr ⟨(A.two_iff.mp t).1,bad⟩,fun a => (mem_erase.mp (inside hg a)).1 rfl,ne⟩)
  rw [t] at h
  omega

end Graver.CofactorFan.Extra

import Graver.BadLine.Ratios
import Graver.BadLine.Clear

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

theorem fixed (S : Setup G A c) (Q : Dual n) (kill : ∀ x ∈ A.system G, Q x = 0)
    (f : Graver.Edge n) (m : onSet (labels G v) f) (off : ¬ onSet (leaves G v c) f) :
    Q (row true f) = 0 := by
  apply kill
  have ne := f.property.ne
  rcases mem_insert.mp m.1 with h|h <;> rcases mem_insert.mp m.2 with u|u
  · exact (ne (h.trans u.symm)).elim
  · exact mem_sup_right (subset_span ⟨f,FlatProof.join_edge (h ▸ ne : v ≠ f.val.2)
      (.inl h) (.inr rfl) u,rfl⟩)
  · exact mem_sup_right (subset_span ⟨f,FlatProof.join_edge (u ▸ ne.symm : v ≠ f.val.1)
      (.inr u) (.inl rfl) h,rfl⟩)
  have hit : touches f c := by
    by_contra no
    exact off ⟨mem_erase.mpr ⟨fun eq => no (.inl eq),h⟩,mem_erase.mpr ⟨fun eq => no (.inr eq),u⟩⟩
  have le : A.system (without G v) ≤ A.system G :=
    sup_le_sup_left (rows_mono _ (fun _ h => h.1)) _
  exact le ((S.law f ⟨h,u⟩).mpr hit)

/-- A failed double V gives a prescribed polynomial line of rates on
the six local labels. The proof allows arbitrary extra polynomial rows
that vanish at the apex and are independent of its indeterminates. -/
theorem exists_line (S : Scene G A) :
    ∃ c ∈ neighbors G v, ∃ p : Graver.Edge n → Poly n,
      ∃ q : (Slot n → FieldAt n) →ₗ[FieldAt n] FieldAt n,
      (∀ u ∉ insert v (neighbors G v), ∀ z e,
        MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n)) (Crossing.draw u z) (p e) =
          algebraMap (Poly n) (FieldAt n) (p e)) ∧
      (∀ e, p e ≠ 0 ↔ onSet ((neighbors G v).erase c) e) ∧
      (∀ x ∈ A.system G, q x = 0) ∧
      (∀ e, onSet (insert v (neighbors G v)) e →
        q (Zero.row true e) = algebraMap (Poly n) (FieldAt n) (p e)) := by
  obtain ⟨c,m,a⟩ := S.center
  have law (g) (hg : onSet (neighbors G v) g) :
      A.spans (without G v) g ↔ touches g c := by
    constructor
    · intro sp
      by_contra no
      have x := (a _ hg.1).mpr (fun h => no (.inl h))
      have y := (a _ hg.2).mpr (fun h => no (.inr h))
      exact (S.full x y (.inl rfl) (.inr rfl) g.property.ne).2 sp
    intro h
    by_contra no
    exact (a c m).mp ⟨g,⟨hg,no⟩,h⟩ rfl
  let P : Setup G A c := ⟨S,m,law⟩
  obtain ⟨Q,kill,e,he,ne⟩ := P.choose
  obtain ⟨p,r,inv,sz,eq⟩ := clear (leaves G v c) Q e ne
    (fun _ h => P.all Q kill he h) (fixed P Q kill)
  refine ⟨c,m,p,r • Q,fun u hu z e => inv e u hu z,sz,?_,?_⟩
  · intro x hx
    simp [kill x hx]
  intro f hf
  exact eq f hf

end Graver.BadLine

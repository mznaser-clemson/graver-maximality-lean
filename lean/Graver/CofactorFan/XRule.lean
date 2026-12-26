import Graver.CofactorFan.Evaluate
import Graver.CofactorFan.ExtraFacts

/-! The X obstruction for stars with fixed old constraints. -/
noncomputable section
namespace Graver.CofactorFan.Extra
open Spokes Complete Finset Comparison Midpoint Zero One Submodule Crossing
open scoped Classical
set_option maxHeartbeats 700000
variable {n : ℕ} {v : Fin n} {G : Family (Graver.Edge n)} {e f g : Graver.Edge n}
variable (A : Extra v)

theorem lower (D : Fan G v) (e f : Spokes.Pair) (dis : Spokes.Disjoint e f) :
    A.rank (add (add (without G v) (D.pair e)) (D.pair f)) + 3 ≤ A.rank G := by
  have ac : e.lo ≠ f.lo := fun h => dis ⟨f.lo,.inl h,.inl rfl⟩
  have ad : e.lo ≠ f.hi := fun h => dis ⟨f.hi,.inl h,.inr rfl⟩
  have bc : e.hi ≠ f.lo := fun h => dis ⟨f.lo,.inr h,.inl rfl⟩
  have bd : e.hi ≠ f.hi := fun h => dis ⟨f.hi,.inr h,.inr rfl⟩
  obtain ⟨j,miss⟩ : ∃ j : Vertex, j ∉ ({e.lo,e.hi,f.lo,f.hi} : Finset Vertex) := by
    by_contra! bad
    have h := (card_le_card (show univ ⊆ ({e.lo,e.hi,f.lo,f.hi} : Finset Vertex)
      from fun j _ => bad j)).trans card_le_four
    exact (by decide : ¬ ((univ : Finset Vertex).card ≤ 4)) h
  simp only [mem_insert,mem_singleton,not_or] at miss
  have h := regular (D.atLabel e.lo) (D.atLabel e.hi) (D.atLabel f.lo) (D.atLabel f.hi)
    (D.atLabel j) (D.injective.ne e.ordered.ne) (D.injective.ne ac) (D.injective.ne ad)
    (D.injective.ne (Ne.symm miss.1)) (D.injective.ne bc) (D.injective.ne bd)
    (D.injective.ne (Ne.symm miss.2.1)) (D.injective.ne f.ordered.ne)
    (D.injective.ne (Ne.symm miss.2.2.1)) (D.injective.ne (Ne.symm miss.2.2.2))
  obtain ⟨q,he,hf,ht,li⟩ := intersection h
  let U := rows (FieldAt n) (row true) (add (add (without G v) (D.pair e)) (D.pair f))
  have hu : U ≤ Crossing.placed G v q := by
    apply span_le.mpr
    rintro _ ⟨z,((hz|rfl)|rfl),rfl⟩
    · exact preserve q hz
    · exact recover q _ (fan_adj D _) (fan_adj D _) he
    · exact recover q _ (fan_adj D _) (fan_adj D _) hf
  refine A.price (q:=q) (hu.trans le_sup_right) ?_ _ li ?_
  · intro z hz
    exact hz.elim (fun h => h.elim And.right
      (fun e' => e'.symm ▸ fan_off D e)) (fun f' => f'.symm ▸ fan_off D f)
  intro i
  fin_cases i
  · exact axis q _ (fan_adj D e.lo) (unscale he.1)
  · exact axis q _ (fan_adj D f.lo) (unscale hf.1)
  · exact axis q _ (fan_adj D j) ht


theorem intersect (D : Fan G v) (low : A.rank G ≤ A.rank (without G v) + 4)
    (he : onSet (neighbors G v) e) (hf : onSet (neighbors G v) f)
    (t : A.two (without G v) e f) : ∃ i, touches e i ∧ touches f i := by
  obtain ⟨p,rfl⟩ := D.pair_onto he
  obtain ⟨q,rfl⟩ := D.pair_onto hf
  by_contra no
  have disj : Spokes.Disjoint p q := by
    rintro ⟨a,u,w⟩
    have hit (r : Spokes.Pair) (m : r.hits a) : touches (D.pair r) (D.atLabel a) :=
      m.imp (congrArg D.atLabel) (congrArg D.atLabel)
    exact no ⟨_,hit p u,hit q w⟩
  have h := A.lower D p q disj
  rw [t] at h
  omega

end Graver.CofactorFan.Extra

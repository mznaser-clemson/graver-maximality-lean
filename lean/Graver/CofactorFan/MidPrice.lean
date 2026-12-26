import Graver.CofactorFan.CfMid
import Graver.CofactorFan.Evaluate
import Graver.CofactorFan.ExtraFacts
import Graver.FlatProof.Bodies

/-! On specializing to a line through two neighbors, the forced old
row leaves room for no further independent old row. -/
noncomputable section
namespace Graver.CofactorFan.Extra
open Spokes Complete Finset Comparison Midpoint Zero One Submodule
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j : Fin n} {e f : Graver.Edge n}
variable (A : Extra v)

theorem old_row (e : Graver.Edge n) (off : ¬ touches f v) :
    row true f = testRow true (position v e.val.1 e.val.2) f := by
  have l : f.val.1 ≠ v := fun h => off (.inl h)
  have r : f.val.2 ≠ v := fun h => off (.inr h)
  change direct f.val.1 f.val.2 (Zero.direction true (diff f)) = _
  unfold testRow spoke
  simp [diff,position,l,r]
  rfl

theorem contains_old (he : onSet (neighbors G v) e) :
    A.system (add (without G v) e) ≤ A.placed G (center e.val.1 e.val.2) := by
  refine sup_le_sup_left (span_le.mpr ?_) _
  rintro _ ⟨g,h|rfl,rfl⟩
  · exact Crossing.preserve _ h
  exact paired true ((graph_adj _ _ _).mp he.1) ((graph_adj _ _ _).mp he.2)

theorem mid_price (five : valence G v = 5) (he : onSet (neighbors G v) e)
    (off : ¬ touches f v) (mem : row true f ∈ A.placed G (center e.val.1 e.val.2)) :
    A.rank (add (add (without G v) e) f) + 3 ≤ A.rank G := by
  let a := e.val.1
  let b := e.val.2
  have ab : a ≠ b := e.property.ne
  have ma : a ∈ neighbors G v := he.1
  have mb : b ∈ (neighbors G v).erase a := mem_erase.mpr ⟨ab.symm,he.2⟩
  obtain ⟨T,sub,num⟩ := exists_subset_card_eq (s:=((neighbors G v).erase a).erase b)
    (n:=2) (by rw [card_erase_of_mem mb,card_erase_of_mem ma,card_neighbors,five]; decide)
  obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp num
  have cm := sub (show c ∈ ({c,d} : Finset _) by simp)
  have dm := sub (show d ∈ ({c,d} : Finset _) by simp)
  simp only [mem_erase] at cm dm
  let u := fun t => Zero.direction true (Midpoint.direction a b t)
  have li : LinearIndependent (FieldAt n) ![u a,u c,u d] :=
    Midpoint.cofactor_independent a b c d ab cm.2.1.symm dm.2.1.symm cm.1.symm dm.1.symm cd
  have lift (t) (ht : t ∈ neighbors G v) :
      ∃ y ∈ Crossing.placed G v (center a b), project v y = u t :=
    Crossing.axis (center a b) t ((graph_adj _ _ _).mp ht) ⟨1,by rw [one_smul]; rfl⟩
  refine A.price (q:=center a b) ?_ ?_ _ li ?_
  · apply span_le.mpr
    rintro _ ⟨g,h|rfl,rfl⟩
    · exact A.contains_old he (mem_sup_right (subset_span ⟨g,h,rfl⟩))
    exact mem
  · rintro g ((h|rfl)|rfl)
    · exact h.2
    · exact fun t => off_neighbors (inside he t)
    exact off
  intro t
  fin_cases t
  · exact lift a ma
  · exact lift c cm.2.2
  · exact lift d dm.2.2

theorem omit_end {b : Finset (Fin n)} (big : 5 ≤ b.card) (off : j ∉ b)
    (hit : touches e j) (hf : onSet b f) :
    testRow true (position v e.val.1 e.val.2) f ∈
      rows (FieldAt n) (testRow true (position v e.val.1 e.val.2)) (Spokes.erase (onSet b) f) := by
  rcases hit with h|h
  · subst j
    have eq : position v e.val.1 e.val.2 = position v e.val.2 e.val.1 := by
      funext s
      simp [position,center,add_comm]
    rw [eq]
    exact midpoint_circuit big off e.property.ne.symm hf
  subst j
  exact midpoint_circuit big off e.property.ne hf

end Graver.CofactorFan.Extra

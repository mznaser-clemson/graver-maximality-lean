import Graver.Comparison.Table

/-! # Weak order from the two cofactor extensions

We induct on the number of labels. A failure would give a spatial
basis of low average degree on which the cofactor rank drops.
Deleting a vertex of degree at most five leaves a free old graph.
Only its independent augmentations need to transfer.
-/

namespace Graver.Comparison
open Spokes Finset Complete
open scoped Classical

variable {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n}

theorem low_vertex (hn : 3 ≤ n) (free : spatial n G = size G) :
    ∃ v, valence G v ≤ 5 := by
  by_contra! h
  have hi (i : Fin n) : 6 ≤ (graphOf G).degree i := by rw [degreeOf]; exact h i
  have total := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    SimpleGraph.sum_degrees_eq_twice_card_edges,sizeOfGraph] at total
  have full := spatial_full hn
  have le : spatial n G ≤ spatial n (allEdges (Graver.Edge n)) :=
    (spatial n).mono (fun _ _ => trivial)
  omega

theorem restore (ext : XandV) (free : spatial n G = size G) (low : valence G v ≤ 5)
    (old : ∀ A : Family (Graver.Edge n), (∀ e, A e → ¬ touches e v) →
      spatial n A ≤ cofactor n A) :
    spatial n G = cofactor n G := by
  have inc : incl (without G v) G := fun _ he => he.1
  have a := extend_size (spatial n) (without G v) inc
  have b := rank_bound (cofactor n) (without G v)
  have c := old (without G v) (fun _ h => h.2)
  have eq : spatial n (without G v) = cofactor n (without G v) := by omega
  have gain : spatial n G = spatial n (without G v) + valence G v := by
    have := Graver.partition G v
    omega
  rcases (show valence G v ≤ 3 ∨ valence G v = 4 ∨ valence G v = 5 by omega)
    with small|four|five
  · exact gain.trans ((congrArg (· + valence G v) eq).trans
      ((cofactor_rules n).zeroExtension G v small).symm)
  · have movable : ¬ priorRigid (spatial n) touches G v := by
      intro closed
      have h : spatial n G = spatial n (without G v) + 3 :=
        (spatial_rules n).four_closed (nodup_toList _) (by simp [listing]) four closed
      omega
    unfold priorRigid at movable
    push_neg at movable
    obtain ⟨e,he,hm⟩ := movable
    have iso : ∀ f, add (without G v) e f → ¬ touches f v := by
      rintro _ (hf|rfl)
      · exact hf.2
      exact he.1
    have hi := old _ iso
    have lift : ¬ (cofactor n).spans (without G v) e := by
      change ¬ (spatial n).spans (without G v) e at hm
      unfold Spokes.Rank.spans at *
      have := (spatial n).self_le (without G v) e
      omega
    rw [gain,eq,four]
    exact ((cofactor_rules n).oneExtension G v four e he lift).symm
  · obtain ⟨D⟩ := getFan five
    have hr : D.rel (spatial n) star = 5 := by
      rw [D.rel_star,gain,five]
      omega
    have hc := transfer_five (D.basic (spatial_rules n)) (D.extensions ext)
      (D.old_transfer old eq) hr
    rw [D.rel_star] at hc
    omega

/-- All-orders weak comparison of the actual generic matrix ranks.
Only X and double-V remain as extension hypotheses. -/
theorem weak_order (ext : XandV) : WeakOrder := by
  intro n
  induction n with
  | zero =>
    intro G
    exact (through_eleven (by decide) G).le
  | succ n ih =>
    intro E
    by_cases hn : 3 ≤ n + 1
    · by_contra! gap
      obtain ⟨G,free,_,bad⟩ := discrepancy_basis (cofactor (n+1)) (spatial (n+1)) E gap
      obtain ⟨v,hv⟩ := low_vertex hn free
      apply bad.ne
      symm
      apply restore ext free hv
      intro A iso
      rw [Isolated.spatial_delete v A iso,Isolated.cofactor_delete v A iso]
      exact ih _
    · exact (through_eleven (by omega) E).le

end Graver.Comparison

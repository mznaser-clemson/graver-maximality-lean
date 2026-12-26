import Graver.FlatProof.SmallBody
import Graver.Comparison.Table

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

/-- The only degree input needed from the ear count in Lemma 5.6. -/
def LowDrop (n : ℕ) : Prop :=
  ∀ F : Family (Graver.Edge n), Closed F → (∃ e, F e) → Cyclic F →
    ∃ v, 0 < valence F v ∧ cofactor n F ≤ cofactor n (without F v) + 4

/-- A weaker version of covering all cyclic flats by copies of K₅. -/
def BodyAtEach (n : ℕ) : Prop :=
  ∀ F : Family (Graver.Edge n), Closed F → (∃ e, F e) → Cyclic F →
    ∀ v, 0 < valence F v → ∃ S ⊆ neighbors F v, 4 ≤ S.card ∧ incl (onSet S) F

theorem LowDrop.of_cover (law : LowDrop n) (cover : BodyAtEach n) : FlatFormula n := by
  apply SmallBody.formula
  intro F flat ne cyc
  obtain ⟨i,pos,small⟩ := law F flat ne cyc
  exact ⟨i,small,cover F flat ne cyc i pos⟩

theorem strict (cyc : Cyclic F) (pos : 0 < valence F v) :
    cofactor n F < cofactor n (without F v) + valence F v := by
  rw [incidence] at pos
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨fe,te⟩ := (mem_filter.mp he).2
  have le := (cofactor n).mono (incl_erase_add F e)
  rw [cyc _ fe] at le
  have sub : incl (without F v) (Spokes.erase F e) :=
    fun _ m => ⟨m.1,fun t => m.2 (t ▸ te)⟩
  have high := extend_size (cofactor n) _ sub
  have eq : add (Spokes.erase F e) e = F := by
    funext f
    exact propext ⟨fun m => m.elim And.left (fun h => h ▸ fe),incl_erase_add _ _ _⟩
  have step := grows (B:=Spokes.erase F e) (e:=e) (fun h => h.2 rfl)
  rw [eq] at step
  have := Graver.partition F v
  omega

theorem degree_four (cyc : Cyclic F) (pos : 0 < valence F v) : 4 ≤ valence F v := by
  by_contra! low
  have eq : cofactor n F = cofactor n (without F v) + valence F v :=
    (cofactor_rules n).zeroExtension _ _ (show valence F v ≤ 3 by omega)
  exact (strict cyc pos).ne eq

theorem small_neighbor (ext : XandV) (flat : Closed F) (cyc : Cyclic F)
    (pos : 0 < valence F v)
    (drop : cofactor n F ≤ cofactor n (without F v) + 4) :
    ∃ S ⊆ neighbors F v, 4 ≤ S.card ∧ incl (onSet S) F := by
  have four := degree_four cyc pos
  by_cases eq : valence F v = 4
  · refine ⟨neighbors F v,Subset.rfl,by rwa [card_neighbors],?_⟩
    intro e he
    by_contra miss
    have lower := lower_four flat Subset.rfl (by rwa [card_neighbors]) he miss
    have le := (cofactor n).mono (show incl (keep F v (neighbors F v)) F from fun _ m => m.1)
    have := strict cyc pos
    omega
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (s:=neighbors F v) (n:=5)
    (by rw [card_neighbors];omega)
  let A := keep F v T
  have near : neighbors A v = T := keep_neighbors sub
  have deg : valence A v = 5 := by rw [← card_neighbors,near,card]
  have off : without A v = without F v := keep_old _ _ _
  have inc : incl A F := fun _ m => m.1
  by_cases gain : cofactor n (without A v) + 2 ≤ cofactor n (filled A v)
  · by_contra! no
    have high := five_gain ext deg gain (by
      intro U hU size
      rw [near] at hU
      have bad := no U (hU.trans sub) size.ge
      unfold incl at bad
      push_neg at bad
      obtain ⟨f,hf,m⟩ := bad
      rw [off]
      exact ⟨f,hf,misses_in_old flat m⟩)
    rw [off] at high
    have le := (cofactor n).mono inc
    omega
  refine ⟨T,sub,by omega,?_⟩
  intro e he
  exact flat _ ((cofactor n).spans_mono inc (small_gain_span ext deg (by omega) e (by rwa [near])))

theorem LowDrop.of_doubleV (law : LowDrop n) (dv : DoubleV) : FlatFormula n := by
  apply SmallBody.formula
  intro F flat ne cyc
  obtain ⟨i,pos,small⟩ := law F flat ne cyc
  exact ⟨i,small,small_neighbor dv.extensions flat cyc pos small⟩

end Graver.FlatProof

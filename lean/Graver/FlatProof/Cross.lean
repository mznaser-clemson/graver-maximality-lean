import Graver.FlatProof.Induct
import Graver.Comparison.X

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

theorem misses_in_old (flat : Closed F) (miss : ¬ F e) :
    ¬ (cofactor n).spans (without F v) e :=
  fun sp => miss (flat _ ((cofactor n).spans_mono (fun _ h => h.1) sp))

theorem two_places {s : Finset (Fin n)} (on : onSet s e) :
    ({e.val.1,e.val.2} : Finset (Fin n)) ⊆ s := by
  intro i h
  rcases mem_insert.mp h with rfl|q
  · exact on.1
  exact (mem_singleton.mp q).symm ▸ on.2

/-- Two disjoint missing old pairs cannot both raise rank if the entire
star costs at most four. Only the X rule is used. -/
theorem cross_span (flat : Closed F)
    (big : 5 ≤ (neighbors F v).card)
    (small : cofactor n F ≤ cofactor n (without F v) + 4)
    {f : Graver.Edge n} (em : onSet (neighbors F v) e) (fm : onSet (neighbors F v) f)
    (dis : ∀ i, touches e i → ¬ touches f i) (miss : ¬ F e) :
    (cofactor n).spans (add (without F v) e) f := by
  let S := ({e.val.1,e.val.2} ∪ {f.val.1,f.val.2} : Finset (Fin n))
  have num : S.card ≤ 5 := by
    have u := card_insert_le e.val.1 {e.val.2}
    have t := card_insert_le f.val.1 {f.val.2}
    rw [card_singleton] at u t
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨T,left,sub,count⟩ := exists_subsuperset_card_eq
    (union_subset (two_places em) (two_places fm)) num big
  have deg : valence (keep F v T) v = 5 := by rw [← card_neighbors,keep_neighbors sub,count]
  obtain ⟨D⟩ := getFan deg
  have he : onSet (neighbors (keep F v T) v) e := by
    rw [keep_neighbors sub]
    exact ⟨left (by simp),left (by simp)⟩
  have hf : onSet (neighbors (keep F v T) v) f := by
    rw [keep_neighbors sub]
    exact ⟨left (by simp),left (by simp)⟩
  obtain ⟨p,rfl⟩ := D.pair_onto he
  obtain ⟨q,rfl⟩ := D.pair_onto hf
  have disj : Spokes.Disjoint p q := by
    rintro ⟨a,u,t⟩
    have hit (r : Spokes.Pair) (m : r.hits a) : touches (D.pair r) (D.atLabel a) :=
      m.imp (congrArg D.atLabel) (congrArg D.atLabel)
    exact dis _ (hit p u) (hit q t)
  by_contra gone
  have no := misses_in_old (v:=v) flat miss
  have more : twoMore D p q := by
    let r := cofactor n
    have t := r.self_le (without F v) (D.pair p)
    have u := r.unit (without F v) (D.pair p)
    have b := r.self_le (add (without F v) (D.pair p)) (D.pair q)
    have c := r.unit (add (without F v) (D.pair p)) (D.pair q)
    unfold Spokes.Rank.spans at no gone
    unfold twoMore
    rw [show without (keep F v T) v = without F v from keep_old _ _ _]
    unfold r at *
    omega
  have eq := Crossing.x_extension D p q more disj
  rw [show without (keep F v T) v = without F v from keep_old _ _ _] at eq
  have le := (cofactor n).mono (show incl (keep F v T) F from fun _ m => m.1)
  omega

theorem lower_four (flat : Closed F) (sub : b ⊆ neighbors F v)
    (big : 4 ≤ b.card) (em : onSet b e) (miss : ¬ F e) :
    cofactor n (without F v) + 4 ≤ cofactor n (keep F v b) := by
  have num : ({e.val.1,e.val.2} : Finset (Fin n)).card ≤ 4 := by
    exact (card_insert_le _ _).trans (by rw [card_singleton]; decide)
  obtain ⟨T,left,le,count⟩ := exists_subsuperset_card_eq (two_places em) num big
  have up := le.trans sub
  have deg : valence (keep F v T) v = 4 := by rw [← card_neighbors,keep_neighbors up,count]
  have ti : onSet T e := ⟨left (by simp),left (by simp)⟩
  have near : neighborsClique touches (keep F v T) v e := by
    refine ⟨fun t => off_neighbors (sub (inside em t)),?_⟩
    intro i hi
    apply (One.graph_adj _ _ _).mp
    change i ∈ neighbors _ _
    rw [keep_neighbors up]
    exact inside ti hi
  have no := misses_in_old (v:=v) flat miss
  have eq := (cofactor_rules n).oneExtension _ _ deg _ near (by rw [keep_old]; exact no)
  rw [keep_old] at eq
  rw [← eq]
  exact (cofactor n).mono (fun _ m => ⟨m.1,fun t i a r => le (m.2 t i a r)⟩)

end Graver.FlatProof

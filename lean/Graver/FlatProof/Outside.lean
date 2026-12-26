import Graver.FlatProof.Cross

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

variable {S : Finset (Fin n)} {w z : Fin n}

theorem star_inside (S : Finset (Fin n)) :
    incl (keep F v S) (join (without F v) (onSet (insert v S))) := by
  intro e m
  by_cases t : touches e v
  · have aux (i) (ti : touches e i) : i ∈ insert v S :=
      mem_insert.mpr (or_iff_not_imp_left.mpr (fun ne => m.2 t i ne ti))
    exact .inr ⟨aux _ (.inl rfl),aux _ (.inr rfl)⟩
  exact .inl ⟨m.1,t⟩

theorem no_lone (flat : Closed F) (cyc : Cyclic F) (sub : S ⊆ neighbors F v)
    (big : 4 ≤ S.card) (clq : incl (onSet S) F)
    (new : z ∉ S) (vz : z ∈ neighbors F v)
    (gap : ∃ e, onSet (insert z S) e ∧ ¬ F e) :
    ∃ w ∈ neighbors F v, w ∉ S ∧ w ≠ z := by
  by_contra! no
  obtain ⟨f,mf,hf⟩ := gap
  have lo := lower_four flat (insert_subset vz sub) (by rw [card_insert_of_not_mem new];omega) mf hf
  have bound := (cofactor n).mono (show incl (keep F v (insert z S)) F from fun _ m => m.1)
  obtain ⟨ne,e,he,tv,tz⟩ := (One.graph_adj _ _ _).mp vz
  have kept : incl (Spokes.erase F e) (keep F v S) := by
    intro g m
    refine ⟨m.1,?_⟩
    intro t i iv ti
    by_contra out
    have eq := no i ((One.graph_adj _ _ _).mpr ⟨iv.symm,g,m.1,t,ti⟩) out
    subst i
    apply m.2
    have p := g.property
    have q := e.property
    apply Subtype.ext
    apply Prod.ext <;> unfold touches at * <;> omega
  have high := (cofactor n).mono (incl_erase_add F e)
  rw [cyc _ he] at high
  have r := (cofactor n).mono kept
  have p := (cofactor n).mono (star_inside (F:=F) (v:=v) S)
  have off : v ∉ S := fun m => off_neighbors (sub m)
  have endp := clique_cost _ off (away_clique clq off)
  omega

/-- If z and w are two outside neighbors and some w-edge is missing,
X-replacement forces the clique extension at z for a single extra unit
of rank over the old graph. -/
theorem cross_fill (flat : Closed F) (small : cofactor n F ≤ cofactor n (without F v) + 4)
    (sub : S ⊆ neighbors F v) (big : 4 ≤ S.card) (clq : incl (onSet S) F)
    (new : z ∉ S) (vz : z ∈ neighbors F v)
    (vw : w ∈ neighbors F v) (out : w ∉ S) (wz : w ≠ z)
    (em : onSet (insert w S) e) (miss : ¬ F e) :
    incl (onSet (insert z S)) (cl (add (without F v) e)) := by
  have ew : touches e w := by
    by_contra neg
    exact miss (clq e ⟨(mem_insert.mp em.1).resolve_left (fun t => neg (.inl t)),
      (mem_insert.mp em.2).resolve_left (fun t => neg (.inr t))⟩)
  let β := Zero.other w e
  obtain ⟨T,ts,num⟩ := exists_subset_card_eq (s:=S.erase β) (n:=3)
    (by have h := pred_card_le_card_erase (s:=S) (a:=β);omega)
  have st := ts.trans (erase_subset β S)
  have excluded (i) (hi : i ∈ insert z T) : ¬ touches e i := by
    rcases mem_insert.mp hi with rfl|mt
    · intro t
      exact new ((mem_insert.mp (inside em t)).resolve_left wz.symm)
    have iw : i ≠ w := fun g => out (g ▸ st mt)
    have ib : i ≠ β := (mem_erase.mp (ts mt)).1
    unfold β Zero.other at ib
    split at ib <;> unfold touches at * <;> omega
  have old : incl (onSet S) (without F v) :=
    away_clique clq (fun m => off_neighbors (sub m))
  have large : 5 ≤ (neighbors F v).card := by
    have u := card_le_card (insert_subset vz sub)
    rw [card_insert_of_not_mem new] at u
    omega
  have attached : incl (attach S z T) (cl (add (without F v) e)) := by
    rintro f (m|m)
    · exact incl_cl _ f (.inl (old _ m))
    exact cross_span flat large small (on_mono (insert_subset vw sub) _ em)
      (on_mono (insert_subset vz (st.trans sub)) _ m)
      (fun i t g => excluded i (inside m g) t) miss
  exact fun f m => cl_closed _ f (span_three st num new attached m)

end Graver.FlatProof

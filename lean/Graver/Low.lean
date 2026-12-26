import Graver.Result

/-! Section 2.3 numerics on the actual graph. No weak-order hypothesis
is needed once the first failure and witness have been supplied. -/
namespace Graver
open Spokes Finset SimpleGraph Complete
open scoped Classical
noncomputable section

variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

theorem size_mono {A : Family (Edge n)} (h : incl A B) : size A ≤ size B := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ x, h x (mem_filter.mp hx).2⟩

theorem extend_size (r : Spokes.Rank (Edge n)) (A : Family (Edge n)) (h : incl A B) :
    size A + r B ≤ size B + r A := by
  obtain ⟨C,s,t,u,_⟩ := Graver.extend r r B A h (r B) (by omega)
  have := size_mono s
  omega

theorem rank_bound (r : Spokes.Rank (Edge n)) (A : Family (Edge n)) : r A ≤ size A := by
  have := extend_size r nullSet (B:=A) (fun _ h => False.elim h)
  rw [r.zero] at this
  omega

theorem Witness.hereditary (w : Witness B) {A : Family (Edge n)} (h : incl A B) :
    cofactor n A = size A := by
  have := extend_size (cofactor n) A h
  rw [w.free] at this
  exact Nat.le_antisymm (rank_bound _ _) (by omega)

def without (B : Family (Edge n)) (v : Fin n) := removeVertex touches B v
def neighbors (B : Family (Edge n)) (v : Fin n) := (graphOf B).neighborFinset v

theorem card_neighbors : (neighbors B v).card = valence B v := by
  rw [neighbors,card_neighborFinset_eq_degree,degreeOf]

theorem off_neighbors : v ∉ neighbors B v := by
  intro hv
  exact ((One.graph_adj B v v).mp hv).1 rfl

theorem incidence (B : Family (Edge n)) (v : Fin n) :
    valence B v = (univ.filter fun e => B e ∧ touches e v).card := by
  let l := (listing n).filter (fun e => decide (B e ∧ touches e v))
  have eq : l.toFinset = (univ.filter fun e => B e ∧ touches e v) := by
    ext e
    simp [l,listing]
  have nd : l.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
  rw [← eq,List.toFinset_card_of_nodup nd]
  unfold valence Spokes.degree Spokes.count l
  congr 2
  funext e
  simp

theorem partition (B : Family (Edge n)) (v : Fin n) :
    valence B v + size (without B v) = size B := by
  rw [incidence]
  unfold size
  have dis : Disjoint (univ.filter fun e => B e ∧ touches e v)
      (univ.filter (without B v)) := by
    rw [Finset.disjoint_left]
    intro e h h'
    exact (mem_filter.mp h').2.2 (mem_filter.mp h).2.2
  rw [← card_union_of_disjoint dis]
  congr 1
  ext e
  simp only [mem_union,mem_filter,mem_univ,true_and,without,removeVertex]
  tauto

theorem deletion_rank (h : FirstFailure n) (w : Witness B) (v : Fin n) :
    spatial n (without B v) + valence B v = cofactor n B := by
  rw [h.isolated (without B v) v (fun _ g => g.2),
    w.hereditary (fun _ g => g.1),w.free,add_comm, partition]

theorem stress_line (h : FirstFailure n) (w : Witness B) (low : valence B v = 5) :
    spatial n B + 1 = cofactor n B := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp
    (show 0 < (univ.filter fun e => B e ∧ touches e v).card by rw [← incidence,low]; decide)
  obtain ⟨hb,ht⟩ := (mem_filter.mp he).2
  let T := Spokes.erase B e
  have drop : valence T v < valence B v := count_lt (fun _ h => ⟨h.1.1,h.2⟩)
    _ (f:=e) (by simp [listing]) ⟨hb,ht⟩ (fun g => g.1.2 rfl)
  have comp := h.small T v (by omega)
  have le := (spatial n).mono (show incl T B from fun _ g => g.1)
  have hi := ((cofactor n).mono (incl_erase_add B e)).trans ((cofactor n).unit T e)
  have := w.stressed
  omega

def filled (B : Family (Edge n)) (v : Fin n) :=
  join (without B v) (onSet (neighbors B v))

theorem covered : incl B (join (filled B v) (onSet (insert v (neighbors B v)))) := by
  intro e he
  by_cases t : touches e v
  · right
    have aux (a) (ha : touches e a) : a ∈ insert v (neighbors B v) := by
      by_cases eq : a = v
      · exact mem_insert.mpr (.inl eq)
      · exact mem_insert_of_mem ((One.graph_adj _ _ _).mpr ⟨Ne.symm eq,e,he,t,ha⟩)
    exact ⟨aux _ (.inl rfl),aux _ (.inr rfl)⟩
  · exact .inl (.inl ⟨he,t⟩)

theorem neighbor_gain (h : FirstFailure n) (w : Witness B) (low : valence B v = 5) :
    spatial n (filled B v) = spatial n (without B v) + 2 := by
  let c := cofactor n
  let T := neighbors B v
  let C := onSet (insert v T)
  have cap := c.mono (covered (B:=B) (v:=v))
  have overlap : incl (onSet T) (meet (filled B v) C) := by
    intro e he
    exact ⟨.inr he,mem_insert_of_mem he.1,mem_insert_of_mem he.2⟩
  have common := c.mono overlap
  have sub := c.submod (filled B v) C
  have plus : c C = c (onSet T) + 3 := by
    rw [show C = onSet (insert v T) by rfl,Complete.add_vertex (cofactor_rules n) off_neighbors]
    simp [T,card_neighbors,low,c]
  have goal : c B ≤ c (filled B v) + 3 := by
    change c B ≤ c (join (filled B v) C) at cap
    omega
  have isolated : ∀ e, filled B v e → ¬ touches e v := by
    rintro e (he|he)
    · exact he.2
    · exact fun ht => off_neighbors (inside he ht)
  have below := c.mono (show incl (filled B v) (onSet (univ.erase v)) from by
    intro e he
    have miss := isolated e he
    exact ⟨mem_erase.mpr ⟨fun h => miss (.inl h),mem_univ _⟩,
      mem_erase.mpr ⟨fun h => miss (.inr h),mem_univ _⟩⟩)
  have large := first_large h
  have formula := Complete.formula (cofactor_rules n) (univ.erase v)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    if_neg (by omega)] at formula
  have max := cofactor_full (n:=n) (by omega)
  rw [← w.full] at max
  have oldRank := deletion_rank h w v
  rw [h.isolated _ v isolated]
  unfold c at goal below
  omega
/-- Keep the spokes to exactly T while retaining every other old edge. -/
def keep (B : Family (Edge n)) (v : Fin n) (T : Finset (Fin n)) : Family (Edge n) :=
  fun e => B e ∧ (touches e v → ∀ a, a ≠ v → touches e a → a ∈ T)

theorem keep_neighbors {T : Finset (Fin n)} (sub : T ⊆ neighbors B v) :
    neighbors (keep B v T) v = T := by
  ext a
  rw [neighbors,One.graph_adj]
  constructor
  · rintro ⟨ne,e,he,hv,ha⟩
    exact he.2 hv a ne.symm ha
  · intro ha
    obtain ⟨ne,e,hb,hv,he⟩ := (One.graph_adj _ _ _).mp (sub ha)
    refine ⟨ne,e,⟨hb,?_⟩,hv,he⟩
    intro _ t tn ht
    have eq : t = a := by
      unfold touches at *
      omega
    exact eq.symm ▸ ha

theorem keep_old (B : Family (Edge n)) (v : Fin n) (T : Finset (Fin n)) :
    removeVertex touches (keep B v T) v = without B v := by
  funext e
  exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun t => (h.2 t).elim⟩,h.2⟩⟩

theorem four_spokes (h : FirstFailure n) (w : Witness B)
    {T : Finset (Fin n)} (sub : T ⊆ neighbors B v) (card : T.card = 4) :
    spatial n (keep B v T) = spatial n (without B v) + 4 := by
  have four : valence (keep B v T) v = 4 := by rw [← card_neighbors,keep_neighbors sub,card]
  have p := partition (keep B v T) v
  rw [four,show without (keep B v T) v = without B v from keep_old B v T] at p
  rw [h.small _ v four.le,w.hereditary (fun _ g => g.1),
      h.isolated _ v (fun _ g => g.2),w.hereditary (fun _ g => g.1)]
  omega

theorem no_four (h : FirstFailure n) (w : Witness B)
    {T : Finset (Fin n)} (sub : T ⊆ neighbors B v) (card : T.card = 4) :
    ∃ e, onSet T e ∧ ¬ (spatial n).spans (without B v) e := by
  by_contra! closed
  have four : valence (keep B v T) v = 4 := by rw [← card_neighbors,keep_neighbors sub,card]
  have prior : priorRigid (spatial n) touches (keep B v T) v := by
    intro e he
    rw [keep_old]
    apply closed
    have inside (a) (ha : touches e a) : a ∈ T := by
      rw [← keep_neighbors sub]
      exact (One.graph_adj _ _ _).mpr (he.2 a ha)
    exact ⟨inside _ (.inl rfl),inside _ (.inr rfl)⟩
  have cap := (spatial_rules n).four_closed (Finset.nodup_toList _)
    (by simp [listing]) four prior
  rw [keep_old] at cap
  have := four_spokes h w sub card
  omega

end
end Graver


import Graver.Witness

/-! From increasing ordered pairs to the actual simple graph of the witness. -/
namespace Graver
open Spokes SimpleGraph
open scoped Classical
variable {n : ℕ}

def pairOf (e : Edge n) : Sym2 (Fin n) := s(e.val.1,e.val.2)

theorem injPair : Function.Injective (@pairOf n) := by
  intro a b h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have h₁ := a.property
    have h₂ := b.property
    omega

def graphOf (B : Family (Edge n)) := fromEdgeSet (pairOf '' {e | B e})

theorem edgesOf (B : Family (Edge n)) :
    (graphOf B).edgeSet = pairOf '' {e | B e} := by
  rw [graphOf, edgeSet_fromEdgeSet]
  apply Set.Subset.antisymm Set.diff_subset
  rintro _ ⟨e, hb, rfl⟩
  refine ⟨⟨e,hb,rfl⟩, ?_⟩
  intro hd
  exact e.property.ne (Sym2.mk_isDiag_iff.mp hd)

theorem sizeOfGraph (B : Family (Edge n)) :
    (graphOf B).edgeFinset.card = size B := by
  have h : (graphOf B).edgeFinset = (Finset.univ.filter B).image pairOf := by
    ext e
    simp [mem_edgeFinset, edgesOf]
  rw [h, Finset.card_image_of_injective _ injPair]
  rfl

theorem degreeOf (B : Family (Edge n)) (v : Fin n) :
    (graphOf B).degree v = valence B v := by
  let l := (listing n).filter (fun e => decide (B e ∧ touches e v))
  have h : (graphOf B).incidenceFinset v = l.toFinset.image pairOf := by
    ext t
    rw [mem_incidenceFinset]
    change (t ∈ (graphOf B).edgeSet ∧ v ∈ t) ↔ _
    rw [edgesOf]
    simp only [Finset.mem_image, List.mem_toFinset, l, List.mem_filter, listing,
      Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨e,hb,rfl⟩, hv⟩
      exact ⟨e, ⟨hb, by simpa [touches,eq_comm] using (Sym2.mem_iff.mp hv)⟩,rfl⟩
    · rintro ⟨e,⟨hb,hv⟩,rfl⟩
      exact ⟨⟨e,hb,rfl⟩, Sym2.mem_iff.mpr (by simpa [touches,eq_comm] using hv)⟩
  have nd : l.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
  rw [← card_incidenceFinset_eq_degree, h, Finset.card_image_of_injective _ injPair,
      List.toFinset_card_of_nodup nd]
  unfold valence Spokes.degree Spokes.count l
  congr 2
  funext e
  simp

/-- A payment to each ordered pair with the local Section 9 bounds.
The graph and degrees are fixed by B, not additional parameters. -/
structure Allocation (B : Family (Edge n)) where
  pay : Fin n → Fin n → ℕ
  sent : ∀ x, ∑ y, pay x y = if valence B x = 5 then 80 else 0
  low : ∀ x, valence B x ≤ 6 → ∑ y, pay y x = 0
  high : ∀ x, 7 ≤ valence B x → Charge.Receipts x (valence B x) (∑ y, pay y x)

/-- Choose a single basis by two successive maxima. -/
def Best (f g : Family (Edge n) → ℕ) (B : Family (Edge n)) :=
  Witness B ∧ ∀ A : Family (Edge n), Witness A →
    f A < f B ∨ (f A = f B ∧ g A ≤ g B)

theorem optimize (f g : Family (Edge n) → ℕ) (input : ∃ B : Family (Edge n), Witness B) :
    ∃ B, Best f g B := by
  obtain ⟨B,h⟩ := input
  let s : Finset (Family (Edge n)) := Finset.univ.filter Witness
  have hs : ∀ A, A ∈ s ↔ Witness A := by simp [s]
  obtain ⟨C,hC,first⟩ := s.exists_max_image f ⟨B,(hs B).mpr h⟩
  let t := s.filter (fun A => f A = f C)
  obtain ⟨D,hD,second⟩ := t.exists_max_image g ⟨C,Finset.mem_filter.mpr ⟨hC,rfl⟩⟩
  obtain ⟨hd,eq⟩ := Finset.mem_filter.mp hD
  refine ⟨D,(hs D).mp hd,?_⟩
  intro A ha
  have mem := (hs A).mpr ha
  rw [eq]
  rcases (first A mem).eq_or_lt with he|lt
  · exact Or.inr ⟨he,second A (Finset.mem_filter.mpr ⟨mem,he⟩)⟩
  · exact Or.inl lt

/-- The remaining hypotheses are substantive open obligations, especially
the construction from local geometry of an allocation on the same basis. -/
theorem reduction
    (weak : ∀ n E, spatial n E ≤ cofactor n E)
    (full : ∀ n, 3 ≤ n → cofactor n (allEdges (Edge n)) + 6 = 3 * n)
    (small : ∀ n, FirstFailure n → ∀ A v, valence A v ≤ 4 → spatial n A = cofactor n A)
    (score twins : ∀ m, Family (Edge m) → ℕ)
    (allocate : ∀ n, FirstFailure n → ∀ B : Family (Edge n), Best (score n) (twins n) B →
      Nonempty (Allocation B)) : RankEquality := by
  apply of_distribution
  intro m hm fail
  obtain ⟨B,best⟩ := optimize (score m) (twins m) (witness fail (weak m) (small m fail))
  obtain ⟨a⟩ := allocate m fail B best
  have w := best.1
  have lower (v : Fin m) : 5 ≤ (graphOf B).degree v := by
    rw [degreeOf]
    exact w.minDegree v
  have bound := (graphOf B).degree_lt_card_verts ⟨0,by omega⟩
  rw [Fintype.card_fin] at bound
  have := lower ⟨0,by omega⟩
  have edgeCount : (graphOf B).edgeFinset.card + 6 = 3 * m := by
    rw [sizeOfGraph, ← w.free, w.full]
    exact full m (by omega)
  refine ⟨⟨graphOf B, edgeCount, lower, a.pay, ?_, ?_, ?_⟩⟩
  · intro x
    rw [degreeOf]
    exact a.sent x
  · intro x
    rw [degreeOf]
    exact a.low x
  · intro x
    rw [degreeOf]
    exact a.high x
end Graver


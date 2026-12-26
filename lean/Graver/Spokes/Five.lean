import Std

/-!
# Five spokes (Lemma 2.2)

Rank is measured relative to an old graph. The local ground set consists
of ten unordered pairs among five vertices and the five fresh spokes.
The cofactor extension results are explicit hypotheses of the theorem.
-/
set_option autoImplicit false
namespace Graver.Spokes

abbrev Family (α : Type) := α → Prop
variable {α β : Type}
def incl (A B : Family α) : Prop := ∀ e, A e → B e
def nullSet : Family α := fun _ => False
def join (A B : Family α) : Family α := fun e => A e ∨ B e
def meet (A B : Family α) : Family α := fun e => A e ∧ B e
def add (A : Family α) (e : α) : Family α := fun f => A f ∨ f = e
def one (e : α) : Family α := add nullSet e
def two (e f : α) : Family α := add (one e) f

structure Rank (α : Type) where
  val : Family α → Nat
  zero : val nullSet = 0
  mono : ∀ {A B}, incl A B → val A ≤ val B
  unit : ∀ A e, val (add A e) ≤ val A + 1
  submod : ∀ A B, val (join A B) + val (meet A B) ≤ val A + val B

instance : CoeFun (Rank α) (fun _ => Family α → Nat) := ⟨Rank.val⟩

def liftEdges (E : Family α) (f : β → α) (A : Family β) : Family α :=
  fun e => E e ∨ ∃ x, A x ∧ f x = e

/-- Pull back the contracted rank r(E + f(A)) - r(E). -/
def relative (r : Rank α) (E : Family α) (f : β → α) : Rank β where
  val A := r (liftEdges E f A) - r E
  zero := by
    have h : incl (liftEdges E f nullSet) E := by
      rintro e (he | ⟨x, hx, _⟩)
      · exact he
      · exact False.elim hx
    exact Nat.sub_eq_zero_of_le (r.mono h)
  mono := by
    intro A B h
    apply Nat.sub_le_sub_right
    apply r.mono
    rintro e (he | ⟨x, hx, hxe⟩)
    · exact Or.inl he
    · exact Or.inr ⟨x, h x hx, hxe⟩
  unit := by
    intro A e
    have h : incl (liftEdges E f (add A e)) (add (liftEdges E f A) (f e)) := by
      rintro x (hx | ⟨y, (hy | rfl), rfl⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
      · exact Or.inr rfl
    have m := r.mono h
    have u := r.unit (liftEdges E f A) (f e)
    omega
  submod := by
    intro A B
    have j : incl (liftEdges E f (join A B)) (join (liftEdges E f A) (liftEdges E f B)) := by
      rintro e (he | ⟨x, (hx | hx), hxe⟩)
      · exact Or.inl (Or.inl he)
      · exact Or.inl (Or.inr ⟨x, hx, hxe⟩)
      · exact Or.inr (Or.inr ⟨x, hx, hxe⟩)
    have m : incl (liftEdges E f (meet A B)) (meet (liftEdges E f A) (liftEdges E f B)) := by
      rintro e (he | ⟨x, ⟨ha, hb⟩, hxe⟩)
      · exact ⟨Or.inl he, Or.inl he⟩
      · exact ⟨Or.inr ⟨x, ha, hxe⟩, Or.inr ⟨x, hb, hxe⟩⟩
    have base (S : Family β) : r E ≤ r (liftEdges E f S) := r.mono (fun _ h => Or.inl h)
    have hj := base (join A B)
    have hm := base (meet A B)
    have sub := r.submod (liftEdges E f A) (liftEdges E f B)
    have h := Nat.add_le_add (r.mono j) (r.mono m)
    omega

namespace Rank

def spans (r : Rank α) (A : Family α) (e : α) : Prop := r (add A e) = r A

theorem self_le (r : Rank α) (A : Family α) (e : α) : r A ≤ r (add A e) :=
  r.mono (fun _ h => Or.inl h)

theorem spans_of_mem (r : Rank α) {A : Family α} {e : α} (he : A e) : r.spans A e := by
  apply Nat.le_antisymm _ (r.self_le A e)
  apply r.mono
  rintro x (hx | rfl)
  · exact hx
  · exact he

theorem spans_mono (r : Rank α) {A B : Family α} {e : α}
    (h : incl A B) (hs : r.spans A e) : r.spans B e := by
  have hj : incl (add B e) (join (add A e) B) := by
    rintro x (hx | hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inr hx)
  have hm : incl A (meet (add A e) B) := fun x hx => ⟨Or.inl hx, h x hx⟩
  have u := Nat.add_le_add (r.mono hj) (r.mono hm)
  have s := r.submod (add A e) B
  unfold spans at *
  have h₀ := r.self_le B e
  omega

/-- If all elements of a finite list are spanned, their union costs nothing. -/
theorem rank_of_spanned (r : Rank α) (A : Family α) (xs : List α)
    (hs : ∀ e ∈ xs, r.spans A e) :
    r (join A (fun e => e ∈ xs)) = r A := by
  induction xs with
  | nil =>
      have h : join A (fun e => e ∈ ([] : List α)) = A := by
        funext e
        simp [join]
      rw [h]
  | cons x xs ih =>
      let B := join A (fun e => e ∈ xs)
      have ih' : r B = r A := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
      have h : join A (fun e => e ∈ x :: xs) = add B x := by
        funext e
        simp only [join, B, add, List.mem_cons]
        exact propext (by
          constructor
          · rintro (ha | hx | hs)
            · exact Or.inl (Or.inl ha)
            · exact Or.inr hx
            · exact Or.inl (Or.inr hs)
          · rintro ((ha | hs) | hx)
            · exact Or.inl ha
            · exact Or.inr (Or.inr hs)
            · exact Or.inr (Or.inl hx))
      rw [h]
      exact (r.spans_mono (A := A) (B := B) (fun _ ha => Or.inl ha)
        (hs x (by simp))).trans ih'

/-- A finite family of higher rank supplies an element raising the rank by one. -/
theorem augment (r : Rank α) {A B : Family α} (xs : List α)
    (cover : ∀ e, B e → e ∈ xs) (hlt : r A < r B) :
    ∃ e, B e ∧ r (add A e) = r A + 1 := by
  classical
  apply Classical.byContradiction
  intro hf
  let ys := xs.filter (fun e => decide (B e))
  have hs : ∀ e ∈ ys, r.spans A e := by
    intro e he
    have hb : B e := of_decide_eq_true (List.mem_filter.mp he).2
    have hne : r (add A e) ≠ r A + 1 := fun h => hf ⟨e, hb, h⟩
    have h₁ := r.self_le A e
    have h₂ := r.unit A e
    unfold spans
    omega
  have hsub : incl B (join A (fun e => e ∈ ys)) := by
    intro e hb
    exact Or.inr (List.mem_filter.mpr ⟨cover e hb, decide_eq_true hb⟩)
  have h := r.mono hsub
  rw [r.rank_of_spanned A ys hs] at h
  exact Nat.not_le_of_gt hlt h
end Rank

abbrev Vertex := Fin 5

/-- Ordered representatives of unordered pairs in the five old vertices. -/
structure Pair where
  lo : Vertex
  hi : Vertex
  ordered : lo < hi

def Pair.hits (e : Pair) (a : Vertex) := e.lo = a ∨ e.hi = a

inductive Edge where
  | old (e : Pair)
  | spoke (a : Vertex)

open Edge

def clique : Family Edge
  | old _ => True
  | spoke _ => False

def quartet (a : Vertex) : Family Edge
  | old e => ¬ e.hits a
  | spoke _ => False

def star : Family Edge
  | old _ => False
  | spoke _ => True

def star4 (a : Vertex) : Family Edge
  | old _ => False
  | spoke i => i ≠ a

def star3 (a b : Vertex) : Family Edge
  | old _ => False
  | spoke i => i ≠ a ∧ i ≠ b

def complete := join clique star

def Vee (e f : Pair) (a : Vertex) : Prop := e.hits a ∧ f.hits a
def Disjoint (e f : Pair) : Prop := ¬ ∃ a, Vee e f a
def IndependentTwo (r : Rank Edge) (e f : Pair) : Prop := r (two (old e) (old f)) = 2
def ClosedFour (r : Rank Edge) : Prop := ∃ a, r (quartet a) = 0

/-- These are local consequences of the K5 circuit and zero-extension rules
common to the spatial and cofactor settings. -/
structure Basic (r : Rank Edge) : Prop where
  three : ∀ a b, a ≠ b → r (star3 a b) = 3
  circuit : ∀ a b, a ≠ b → r.spans (join (quartet a) (star3 a b)) (spoke b)

/-- Cofactor extensions in rank notation over the old basis. Clinch,
Jackson and Tanigawa I, Lemma 3.1 and Theorem 3.3. The two adjacent
completions need only be independent separately. -/
structure Extensions (r : Rank Edge) : Prop where
  oneExt : ∀ e a, ¬ e.hits a → r (one (old e)) = 1 → r (star4 a) = 4
  xExt : ∀ e f, IndependentTwo r e f → Disjoint e f → r star = 5
  doubleV : ∀ e f e' f' a b,
    IndependentTwo r e f → IndependentTwo r e' f' →
    Vee e f a → Vee e' f' b → a ≠ b → r star = 5

private def allOld : List Edge :=
  (List.finRange 5).flatMap fun i =>
    (List.finRange 5).filterMap fun j =>
      if h : i < j then some (old ⟨i,j,h⟩) else none

private theorem mem_old (e : Pair) : old e ∈ allOld := by
  rcases e with ⟨i,j,h⟩
  apply List.mem_flatMap.mpr
  refine ⟨i, ?_, List.mem_filterMap.mpr ⟨j, ?_, ?_⟩⟩
  · exact (by decide : ∀ a : Fin 5, a ∈ List.finRange 5) i
  · exact (by decide : ∀ a : Fin 5, a ∈ List.finRange 5) j
  · simp [h]

private theorem old_covers : ∀ e, clique e → e ∈ allOld := by
  rintro (e | a) h
  · exact mem_old e
  · exact False.elim h

private theorem quartet_sub (a : Vertex) : incl (quartet a) clique := by
  rintro (e | i) h
  · trivial
  · exact False.elim h

private theorem four_sub (a : Vertex) : incl (star4 a) star := by
  rintro (e | i) h
  · exact False.elim h
  · trivial

private theorem three_sub (a b : Vertex) : incl (star3 a b) (star4 a) := by
  rintro (e | i) h
  · exact False.elim h
  · exact h.1

private theorem add_four (a : Vertex) : incl star (add (star4 a) (spoke a)) := by
  rintro (e | i) h
  · exact False.elim h
  · by_cases ha : i = a
    · exact Or.inr (congrArg spoke ha)
    · exact Or.inl ha

private theorem add_three (a b : Vertex) : incl (star4 a) (add (star3 a b) (spoke b)) := by
  rintro (e | i) h
  · exact False.elim h
  · by_cases hb : i = b
    · exact Or.inr (congrArg spoke hb)
    · exact Or.inl ⟨h,hb⟩

private theorem other (a : Vertex) : ∃ b : Vertex, a ≠ b := by
  by_cases h : a = 0
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨0,h⟩

private theorem avoid (e : Pair) : ∃ a : Vertex, ¬ e.hits a := by
  apply Classical.byContradiction
  intro h
  have hall (a) : e.hits a := Classical.byContradiction (fun hn => h ⟨a,hn⟩)
  have h₀ := hall 0
  have h₁ := hall 1
  have h₂ := hall 2
  have hne : ∀ i j : Fin 5, (i = 0 ∨ j = 0) → (i = 1 ∨ j = 1) →
      (i = 2 ∨ j = 2) → False := by decide
  exact hne e.lo e.hi h₀ h₁ h₂

variable {r : Rank Edge}

theorem star_le_four (r : Rank Edge) (a : Vertex) : r star ≤ r (star4 a) + 1 :=
  Nat.le_trans (r.mono (add_four a)) (r.unit _ _)

theorem four_bound (h : Basic r) (a : Vertex) :
    3 ≤ r (star4 a) ∧ r (star4 a) ≤ 4 := by
  obtain ⟨b, hab⟩ := other a
  have low := r.mono (three_sub a b)
  have high := Nat.le_trans (r.mono (add_three a b)) (r.unit _ _)
  rw [h.three a b hab] at low high
  exact ⟨low, high⟩

theorem star_bound (h : Basic r) : 3 ≤ r star ∧ r star ≤ 5 := by
  have f := four_bound h 0
  have low := r.mono (four_sub 0)
  have high := star_le_four r 0
  omega

/-- Completing a four-set costs at most three additional spokes onto it.
This uses just the circuit property and independence of three spokes. -/
theorem four_complete (h : Basic r) (a : Vertex) : r (star4 a) ≤ r (quartet a) + 3 := by
  obtain ⟨b, hab⟩ := other a
  have sub : incl (star4 a) (add (join (quartet a) (star3 a b)) (spoke b)) := by
    intro e he
    exact (add_three a b e he).imp_left Or.inr
  have bound := r.mono sub
  have hc := h.circuit a b hab
  unfold Rank.spans at hc
  rw [hc] at bound
  have hm := r.submod (quartet a) (star3 a b)
  rw [h.three a b hab] at hm
  omega

theorem star_le_complete (r : Rank Edge) : r star ≤ r complete :=
  r.mono (fun _ h => Or.inr h)

/-- Complete the old five-set and pay for three spokes. Both remaining
spokes belong to the closure by applying the circuit property twice. -/
theorem completion (h : Basic r) : r complete ≤ r clique + 3 := by
  let B := join clique (star3 0 1)
  have h₁ : r.spans B (spoke 1) := by
    apply r.spans_mono _ (h.circuit 0 1 (by decide))
    intro e he
    exact he.imp_left (quartet_sub 0 e)
  have h₀ : r.spans B (spoke 0) := by
    apply r.spans_mono _ (h.circuit 1 0 (by decide))
    rintro e (hq | hs)
    · exact Or.inl (quartet_sub 1 e hq)
    · cases e with
      | old p => exact False.elim hs
      | spoke i => exact Or.inr ⟨hs.2,hs.1⟩
  have hm := r.submod clique (star3 0 1)
  rw [h.three 0 1 (by decide)] at hm
  have bound : r B ≤ r clique + 3 := Nat.le_trans (Nat.le_add_right _ _) hm
  have sub : incl complete (add (add B (spoke 1)) (spoke 0)) := by
    rintro e (hc | hs)
    · exact Or.inl (Or.inl (Or.inl hc))
    · rcases add_four 0 e hs with ha | ha
      · exact Or.inl ((add_three 0 1 e ha).imp_left Or.inr)
      · exact Or.inr ha
  have h₀' := r.spans_mono (B := add B (spoke 1)) (fun _ hx => Or.inl hx) h₀
  have hu := r.mono sub
  unfold Rank.spans at h₀' h₁
  rw [h₀', h₁] at hu
  exact Nat.le_trans hu bound

/-- A nonloop can be chosen inside any available positive-rank set of
old pairs, even after contracting the previously given graph. -/
theorem choose_pair {S : Family Edge} (sub : incl S clique) (pos : 0 < r S) :
    ∃ e : Pair, S (old e) ∧ r (one (old e)) = 1 := by
  have low : r nullSet < r S := by rw [r.zero]; exact pos
  obtain ⟨u, hu, he⟩ := r.augment allOld (fun x hx => old_covers x (sub x hx)) low
  rw [r.zero] at he
  cases u with
  | old e => exact ⟨e,hu,he⟩
  | spoke i => exact False.elim (sub _ hu)

/-- Every chosen nonloop extends to an independent pair if the clique
gain is at least two. -/
theorem extend_pair (hg : 2 ≤ r clique) (e : Pair) (he : r (one (old e)) = 1) :
    ∃ f : Pair, IndependentTwo r e f := by
  have low : r (one (old e)) < r clique := by omega
  obtain ⟨u, hu, hf⟩ := r.augment allOld old_covers low
  rw [he] at hf
  cases u with
  | old f => exact ⟨f,hf⟩
  | spoke i => exact False.elim hu

/-- A nonzero old gain supplies a four-spoke extension. -/
theorem gain_at_least_four (ext : Extensions r) (hg : 0 < r clique) : 4 ≤ r star := by
  obtain ⟨e, _, he⟩ := choose_pair (fun _ h => h) hg
  obtain ⟨a,ha⟩ := avoid e
  have low := r.mono (four_sub a)
  rw [ext.oneExt e a ha he] at low
  exact low

/-- A witness for one of the two five-spoke replacement operations. -/
def Replacement (r : Rank Edge) : Prop :=
  (∃ e f, IndependentTwo r e f ∧ Disjoint e f) ∨
  ∃ e f e' f' a b, IndependentTwo r e f ∧ IndependentTwo r e' f' ∧
    Vee e f a ∧ Vee e' f' b ∧ a ≠ b

/-- The selection lemma. An old pair avoiding the first V's center always
exists, because its complementary four-set is not already in closure. -/
theorem select_replacement (hg : 2 ≤ r clique) (h4 : ¬ ClosedFour r) : Replacement r := by
  obtain ⟨e, _, he⟩ := choose_pair (fun _ h => h) (show 0 < r clique by omega)
  obtain ⟨f,hf⟩ := extend_pair hg e he
  by_cases hm : ∃ a, Vee e f a
  · obtain ⟨a,ha⟩ := hm
    have pos : 0 < r (quartet a) := Nat.pos_of_ne_zero (fun h => h4 ⟨a,h⟩)
    obtain ⟨e', hq, he'⟩ := choose_pair (quartet_sub a) pos
    obtain ⟨f',hf'⟩ := extend_pair hg e' he'
    by_cases hm' : ∃ b, Vee e' f' b
    · obtain ⟨b,hb⟩ := hm'
      have hab : a ≠ b := by
        intro hab
        subst b
        exact hq hb.1
      exact Or.inr ⟨e,f,e',f',a,b,hf,hf',ha,hb,hab⟩
    · exact Or.inl ⟨e',f',hf',hm'⟩
  · exact Or.inl ⟨e,f,hf,hm⟩

theorem gain_five (ext : Extensions r) (hg : 2 ≤ r clique) (h4 : ¬ ClosedFour r) :
    r star = 5 := by
  rcases select_replacement hg h4 with ⟨e,f,hi,hd⟩ | ⟨e,f,e',f',a,b,hi,hj,hv,hw,hne⟩
  · exact ext.xExt e f hi hd
  · exact ext.doubleV e f e' f' a b hi hj hv hw hne

/-- The complete gain table, including both rank equality and single-edge
closure in the small-gain regimes. -/
structure GainTable (r : Rank Edge) : Prop where
  zero : r clique = 0 → r star = 3
  four : r clique = 1 ∨ (0 < r clique ∧ ClosedFour r) → r star = 4
  five : 2 ≤ r clique → ¬ ClosedFour r → r star = 5
  full : r clique ≤ 1 → r complete = r star
  spans : r clique ≤ 1 → ∀ e : Pair, r.spans star (old e)

/-- Lemma 2.2. Standard rank laws and the specified local extension rules
suffice. None of the at-most-one conclusions assume a closed quartet. -/
theorem fiveSpokes (h : Basic r) (ext : Extensions r) : GainTable r := by
  have low := (star_bound h).1
  have sub := star_le_complete r
  have cap := completion h
  have z : r clique = 0 → r star = 3 := by omega
  have o : r clique = 1 → r star = 4 := by
    intro hg
    have bound := gain_at_least_four ext (by omega)
    omega
  have eq : r clique ≤ 1 → r complete = r star := by
    intro hg
    by_cases h₀ : r clique = 0
    · have hz := z h₀
      omega
    · have ho := o (by omega)
      omega
  refine ⟨z, ?_, gain_five ext, eq, ?_⟩
  · rintro (hg | ⟨hg, a, ha⟩)
    · exact o hg
    · have l := gain_at_least_four ext hg
      have u := four_complete h a
      have t := star_le_four r a
      omega
  · intro hg e
    have covered : incl (add star (old e)) complete := by
      rintro f (hf | rfl)
      · exact Or.inr hf
      · exact Or.inl trivial
    have u := r.mono covered
    rw [eq hg] at u
    exact Nat.le_antisymm u (r.self_le _ _)

/-- The rank-zero test for an old family means every single old pair in
it is in closure, matching the geometric definition in the paper. -/
theorem quartet_closed_iff (r : Rank Edge) (a : Vertex) :
    r (quartet a) = 0 ↔ ∀ e : Pair, ¬ e.hits a → r.spans nullSet (old e) := by
  constructor
  · intro hz e he
    have h : incl (one (old e)) (quartet a) := by
      rintro p (h | rfl)
      · exact False.elim h
      · exact he
    change r (one (old e)) = r nullSet
    have ha := r.mono h
    rw [r.zero]
    omega
  · intro hh
    apply Classical.byContradiction
    intro hn
    obtain ⟨e,he,he'⟩ := choose_pair (quartet_sub a) (Nat.pos_of_ne_zero hn)
    have h := hh e he
    change r (one (old e)) = r nullSet at h
    rw [he',r.zero] at h
    contradiction

/-- Independent local augmentations of the old graph transfer at
the smaller order. They need not have been proved for the fresh star. -/
structure OldTransfer (r c : Rank Edge) : Prop where
  single : ∀ e, r (one (old e)) = 1 → c (one (old e)) = 1
  pair : ∀ e f, IndependentTwo r e f → IndependentTwo c e f

variable {c : Rank Edge}

theorem oldTransfer_of_agreement (agree : ∀ A, incl A clique → r A = c A) :
    OldTransfer r c := by
  have s (e : Pair) : incl (one (old e)) clique := by
    rintro p (h | rfl)
    · exact False.elim h
    · trivial
  refine ⟨fun e he => (agree _ (s e)).symm.trans he, ?_⟩
  intro e f h
  have t : incl (two (old e) (old f)) clique := by
    rintro p (hp | rfl)
    · exact s e p hp
    · trivial
  exact (agree _ t).symm.trans h

/-- The two nontrivial local cases of the weak-order induction. -/
theorem transfer_four (h : Basic r) (ext : Extensions c) (ho : OldTransfer r c)
    (a : Vertex) (hr : r (star4 a) = 4) : c (star4 a) = 4 := by
  have bound := four_complete h a
  obtain ⟨e,ha,he⟩ := choose_pair (quartet_sub a) (show 0 < r (quartet a) by omega)
  exact ext.oneExt e a ha (ho.single e he)

theorem star_independent_needs (h : Basic r) (hr : r star = 5) :
    2 ≤ r clique ∧ ¬ ClosedFour r := by
  have s := star_le_complete r
  have t := completion h
  refine ⟨by omega, ?_⟩
  rintro ⟨a,ha⟩
  have g := four_complete h a
  have f := star_le_four r a
  omega

theorem transfer_five (h : Basic r) (ext : Extensions c) (ho : OldTransfer r c)
    (hr : r star = 5) : c star = 5 := by
  obtain ⟨hg, h4⟩ := star_independent_needs h hr
  rcases select_replacement hg h4 with ⟨e,f,hi,hd⟩ | ⟨e,f,e',f',a,b,hi,hj,hv,hw,hne⟩
  · exact ext.xExt e f (ho.pair e f hi) hd
  · exact ext.doubleV e f e' f' a b (ho.pair e f hi) (ho.pair e' f' hj) hv hw hne

/-- At the first discrepant order one can reverse the transfer for
four spokes using spatial one-extension. The spatial X and double V
rules are *not* used or assumed. The upper bound 2 comes from the two
motions at the deletion, and the strict inequality from dependence. -/
theorem firstDiscrepancy
    (hc : Basic c)
    (oneSpatial : ∀ e a, ¬ e.hits a → r (one (old e)) = 1 → r (star4 a) = 4)
    (agree : ∀ A, incl A clique → r A = c A)
    (independent : c star = 5) (dependent : r star < 5)
    (cap : r clique ≤ 2) :
    r clique = 2 ∧ ¬ ClosedFour r ∧ (∀ a, r (star4 a) = 4) ∧ r star = 4 := by
  obtain ⟨hgain, hn⟩ := star_independent_needs hc independent
  have eq := agree clique (fun _ h => h)
  have notFour : ¬ ClosedFour r := by
    rintro ⟨a,ha⟩
    exact hn ⟨a,(agree _ (quartet_sub a)).symm.trans ha⟩
  have all (a : Vertex) : r (star4 a) = 4 := by
    have pos := Nat.pos_of_ne_zero (show r (quartet a) ≠ 0 from fun h => notFour ⟨a,h⟩)
    obtain ⟨e,ha,he⟩ := choose_pair (quartet_sub a) pos
    exact oneSpatial e a ha he
  have low := r.mono (four_sub 0)
  rw [all 0] at low
  exact ⟨by omega,notFour,all,by omega⟩

/-- Equality for four spokes after padding to five old labels. Both rank
functions satisfy one-extension, and the old ranks agree. -/
theorem lowValenceEquality (hr : Basic r) (hc : Basic c)
    (oneSpatial : ∀ e a, ¬ e.hits a → r (one (old e)) = 1 → r (star4 a) = 4)
    (ext : Extensions c) (agree : ∀ A, incl A clique → r A = c A)
    (a : Vertex) : r (star4 a) = c (star4 a) := by
  by_cases h : r (quartet a) = 0
  · have h' : c (quartet a) = 0 := (agree _ (quartet_sub a)).symm.trans h
    have a₁ := (four_bound hr a).1
    have a₂ := (four_bound hc a).1
    have b₁ := four_complete hr a
    have b₂ := four_complete hc a
    omega
  · obtain ⟨e,ha,he⟩ := choose_pair (quartet_sub a) (Nat.pos_of_ne_zero h)
    rw [oneSpatial e a ha he,
      ext.oneExt e a ha ((oldTransfer_of_agreement agree).single e he)]

/-- §7. A motion after restoration that moves at least one pair of
every four-set forces each spoke to stay outside the closure of the
other four. In the smaller graph the table transfers from c by
agreement. Consequently a stress has zero coefficient on every spoke. -/
theorem moving_quartets (hc : Basic c) (ext : Extensions c)
    (agree : ∀ A, r A = c A)
    (moving : ∀ a, ∃ e : Pair, ¬ e.hits a ∧ ¬ r.spans star (old e)) :
    r star = 5 ∧ ∀ a, ¬ r.spans (star4 a) (spoke a) := by
  have moving' (a : Vertex) : ∃ e : Pair, ¬ e.hits a ∧ ¬ c.spans star (old e) := by
    obtain ⟨e,ha,he⟩ := moving a
    refine ⟨e,ha,?_⟩
    unfold Rank.spans at *
    rw [← agree, ← agree]
    exact he
  have table := fiveSpokes hc ext
  have two : 2 ≤ c clique := by
    obtain ⟨e,_,he⟩ := moving' 0
    apply Nat.le_of_not_lt
    intro h
    exact he (table.spans (by omega) e)
  have noFour : ¬ ClosedFour c := by
    rintro ⟨a,hq⟩
    obtain ⟨e,ha,he⟩ := moving' a
    have h := (quartet_closed_iff c a).mp hq e ha
    exact he (c.spans_mono (fun _ h' => False.elim h') h)
  have five := table.five two noFour
  refine ⟨(agree star).trans five, ?_⟩
  intro a h
  have bound := c.mono (add_four a)
  have low := (four_bound hc a).2
  unfold Rank.spans at h
  rw [agree,agree (star4 a)] at h
  omega

section Retention
/-! A rank-only proof of the simultaneous-deletion step in Lemma 2.3.
Here α denotes the entire (finite) ground set, not the 15-element neighborhood.
T marks edges whose two labels are retained. -/

def erase (B : Family α) (x : α) : Family α := fun f => B f ∧ f ≠ x

theorem incl_erase_add (B : Family α) (x : α) : incl B (add (erase B x) x) := by
  intro y hy
  by_cases h : y = x
  · exact Or.inr h
  · exact Or.inl ⟨hy,h⟩

private theorem drop_nonexchange (c : Rank α) {A B : Family α} {x e : α}
    (sub : incl A B) (hx : A x) (hs : c.spans A e)
    (blocked : c (add (erase B x) e) < c B) :
    c.spans (erase A x) e := by
  have h₁ := c.mono (incl_erase_add A x)
  have h₂ := c.unit (erase A x) x
  apply Classical.byContradiction
  intro hne
  have h₃ := c.self_le (erase A x) e
  have h₄ : incl (add (add (erase A x) e) x) (add A e) := by
    rintro y ((⟨hy,_⟩ | hy) | rfl)
    · exact Or.inl hy
    · exact Or.inr hy
    · exact Or.inl hx
  have h₅ := c.mono h₄
  have h₆ := c.self_le (add (erase A x) e) x
  have key : c.spans (add (erase A x) e) x := by
    unfold Rank.spans at *
    omega
  have sub' : incl (add (erase A x) e) (add (erase B x) e) := by
    rintro y (⟨hy,hyx⟩ | h)
    · exact Or.inl ⟨sub y hy,hyx⟩
    · exact Or.inr h
  have key' := c.spans_mono sub' key
  have h₇ : incl B (add (add (erase B x) e) x) := by
    intro y hy
    exact (incl_erase_add B x y hy).imp_left Or.inl
  have h₈ := c.mono h₇
  unfold Rank.spans at key'
  omega

/-- If no deleted element may be exchanged for e in B, deleting all of
them simultaneously preserves the closure of e. -/
theorem noExchange_spans (c : Rank α) {B T : Family α} {e : α}
    (xs : List α) (cover : ∀ f, B f → ¬ T f → f ∈ xs)
    (hs : c.spans B e)
    (blocked : ∀ f, B f → ¬ T f → c (add (erase B f) e) < c B) :
    c.spans (meet B T) e := by
  suffices aux : ∀ (ys : List α) (A : Family α), incl A B →
      (∀ f, A f → ¬ T f → f ∈ ys) → c.spans A e → c.spans (meet B T) e from
    aux xs B (fun _ h => h) cover hs
  intro ys
  induction ys with
  | nil =>
    intro A sub contains current
    apply c.spans_mono _ current
    intro y hy
    have ht : T y := Classical.byContradiction fun hn =>
      List.not_mem_nil (contains y hy hn)
    exact ⟨sub y hy,ht⟩
  | cons x ys ih =>
    intro A sub contains current
    by_cases h : A x ∧ ¬ T x
    · refine ih (erase A x) (fun y hy => sub y hy.1) ?_ ?_
      · intro y hy hn
        exact (List.mem_cons.mp (contains y hy.1 hn)).resolve_left hy.2
      · exact drop_nonexchange c sub h.1 current (blocked x (sub x h.1) h.2)
    · refine ih A sub ?_ current
      intro y hy hn
      apply (List.mem_cons.mp (contains y hy hn)).resolve_left
      intro heq
      subst y
      exact h ⟨hy, hn⟩

/-- Simultaneous implied-pair preservation. Spatial and cofactor ranks
agree on retained edge families. If replacing a deleted edge by an implied
retained nonedge is impossible at full cofactor rank, the spatial closure
restricted to retained labels is exactly the closure after deletion. -/
theorem simultaneousDeletion (r c : Rank α) (B T : Family α) (xs : List α)
    (cover : ∀ f, B f → ¬ T f → f ∈ xs)
    (full : ∀ S, c S ≤ c B)
    (agree : ∀ S, incl S T → r S = c S)
    (blocked : ∀ e, T e → r.spans B e → ¬ B e →
      ∀ f, B f → ¬ T f → c (add (erase B f) e) ≠ c B) :
    ∀ e, T e → (r.spans B e ↔ r.spans (meet B T) e) := by
  intro e he
  refine ⟨?_,r.spans_mono (fun _ h => h.1)⟩
  intro hs
  by_cases h : B e
  · exact r.spans_of_mem ⟨h,he⟩
  have hc : c.spans B e := Nat.le_antisymm (full _) (c.self_le _ _)
  have key := noExchange_spans c xs cover hc (fun f hf hn =>
    Nat.lt_of_le_of_ne (full _) (blocked e he hs h f hf hn))
  have sub : incl (add (meet B T) e) T := by
    rintro y (⟨_,ht⟩ | rfl)
    · exact ht
    · exact he
  unfold Rank.spans
  rw [agree _ sub, agree (meet B T) (fun _ h' => h'.2)]
  exact key


/-- Count elements of a predicate on the finite list of all edges. In the
graph application the list has no repetitions. The inequality below also
works for lists with repetitions. -/
noncomputable def count (S : Family α) (xs : List α) : Nat := by
  classical
  exact (xs.filter (fun e => decide (S e))).length

theorem count_mono {S T : Family α} (sub : incl S T) (xs : List α) :
    count S xs ≤ count T xs := by
  classical
  unfold count
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hs : S x
    · have ht := sub x hs
      simp [hs, ht, ih]
    · by_cases ht : T x
      · simp [hs, ht]; omega
      · simp [hs, ht, ih]

theorem count_lt {S T : Family α} (sub : incl S T) (xs : List α)
    {f : α} (hf : f ∈ xs) (ht : T f) (hs : ¬ S f) : count S xs < count T xs := by
  classical
  induction xs with
  | nil => exact False.elim (List.not_mem_nil hf)
  | cons x xs ih =>
    rcases List.mem_cons.mp hf with h | h
    · subst x
      have low := count_mono sub xs
      unfold count at *
      simp [hs,ht]
      omega
    · have low := ih h
      unfold count at *
      by_cases hx : S x
      · have ht' := sub x hx
        simp [hx, ht', low]
      · by_cases ht' : T x
        · simp [hx, ht']; omega
        · simp [hx, ht', low]

variable {ν : Type}

/-- An edge survives precisely when neither endpoint was dropped. -/
def retained (incident : α → ν → Prop) (drop : Family ν) : Family α :=
  fun e => ∀ v, drop v → ¬ incident e v

noncomputable def degree (incident : α → ν → Prop) (edges : List α)
    (S : Family α) (v : ν) : Nat := count (fun e => S e ∧ incident e v) edges

/-- Degree-five deletion with the nonexchange hypothesis discharged.
At first discrepancy, equality of ranks at a vertex of degree at most four
follows by the one-extension argument. The list covers the whole edge set.
The proof does not require the degree-five vertices to be nonadjacent. -/
theorem deleteLows (r c : Rank α) (B : Family α) (incident : α → ν → Prop)
    (edges : List α) (allEdges : ∀ e, e ∈ edges) (drop : Family ν)
    (low : ∀ v, drop v → degree incident edges B v = 5)
    (full : ∀ S, c S ≤ c B) (bad : r B < c B)
    (small : ∀ S v, degree incident edges S v ≤ 4 → r S = c S)
    (agree : ∀ S, incl S (retained incident drop) → r S = c S) :
    ∀ e, retained incident drop e → (r.spans B e ↔
      r.spans (meet B (retained incident drop)) e) := by
  refine simultaneousDeletion r c B (retained incident drop) edges
    (fun f _ _ => allEdges f) full agree ?_
  intro e he hr _ f hf hdis hswap
  apply hdis
  intro v hv hfv
  let S := add (erase B f) e
  have sub : incl (fun x => S x ∧ incident x v) (fun x => B x ∧ incident x v) := by
    rintro x ⟨(⟨hx,_⟩ | rfl),hvx⟩
    · exact ⟨hx,hvx⟩
    · exact False.elim (he v hv hvx)
  have hmissing : ¬ (S f ∧ incident f v) := by
    rintro ⟨(⟨_,hne⟩ | hfe),_⟩
    · exact hne rfl
    · exact he v hv (hfe ▸ hfv)
  have hlt : degree incident edges S v < degree incident edges B v :=
    count_lt sub edges (allEdges f) ⟨hf,hfv⟩ hmissing
  rw [low v hv] at hlt
  have hs : incl S (add B e) := by
    rintro x (⟨hx,_⟩ | hxe)
    · exact Or.inl hx
    · exact Or.inr hxe
  have hle := r.mono hs
  unfold Rank.spans at hr
  change c S = c B at hswap
  rw [hr,small S v (by omega),hswap] at hle
  exact Nat.not_le_of_gt bad hle

/-! Low-valence rank equality on the full edge family. These declarations
use the same edge and incidence arguments as degree and deleteLows.
They work without padding the graph to six labels. -/

def removeVertex (inc : α → ν → Prop) (S : Family α) (v : ν) : Family α :=
  fun e => S e ∧ ¬ inc e v

def adjacent (inc : α → ν → Prop) (S : Family α) (v w : ν) : Prop :=
  v ≠ w ∧ ∃ e, S e ∧ inc e v ∧ inc e w

/-- An old pair with both ends in the neighborhood. -/
def neighborsClique (inc : α → ν → Prop) (S : Family α) (v : ν) : Family α :=
  fun e => ¬ inc e v ∧ ∀ w, inc e w → adjacent inc S v w

/-- One copy is required for each rank. Zero-extension includes the
trivial degrees zero, one and two. The K5 assertion says that each
spoke is spanned after its four neighbors are completed. -/
structure LowRules (r : Rank α) (inc : α → ν → Prop) (edges : List α) : Prop where
  zeroExtension : ∀ S v, degree inc edges S v ≤ 3 →
    r S = r (removeVertex inc S v) + degree inc edges S v
  oneExtension : ∀ S v, degree inc edges S v = 4 →
    ∀ e, neighborsClique inc S v e → ¬ r.spans (removeVertex inc S v) e →
    r S = r (removeVertex inc S v) + 4
  circuit : ∀ S v, degree inc edges S v = 4 →
    ∀ z, S z → inc z v → r.spans (join (erase S z) (neighborsClique inc S v)) z

private theorem count_erase_one (xs : List α) (nd : xs.Nodup)
    (P : Family α) (x : α) (hx : x ∈ xs) (hp : P x) :
    count (erase P x) xs + 1 = count P xs := by
  classical
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨hn,hy⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl|hm
    · have eq : (ys.filter fun e => decide (erase P x e)) =
          (ys.filter fun e => decide (P e)) := by
        apply List.filter_congr
        intro z hz
        have ne : z ≠ x := fun h => hn (h ▸ hz)
        simp [erase,ne]
      unfold count
      simp only [List.filter_cons,eq]
      simp [erase,hp]
    · have ne : y ≠ x := fun h => hn (h.symm ▸ hm)
      specialize ih hy hm
      unfold count at *
      by_cases p : P y <;> simp [erase,ne,p] at * <;> omega

private theorem spoke_removed {inc : α → ν → Prop} {S : Family α} {v : ν}
    {x : α} (h : inc x v) :
    removeVertex inc (erase S x) v = removeVertex inc S v := by
  funext y
  apply propext
  exact ⟨fun p => ⟨p.1.1,p.2⟩,
    fun p => ⟨⟨p.1,fun e => p.2 (e.symm ▸ h)⟩,p.2⟩⟩

private theorem exists_spoke {inc : α → ν → Prop} {S : Family α} {v : ν}
    {edges : List α} (h : degree inc edges S v = 4) :
    ∃ z, S z ∧ inc z v := by
  apply Classical.byContradiction
  intro hn
  have eq : (fun e => S e ∧ inc e v) = nullSet := by
    funext e
    exact propext ⟨fun p => hn ⟨e,p⟩, fun p => False.elim p⟩
  unfold degree at h
  rw [eq] at h
  have empty : edges.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  simp [count,nullSet,empty] at h

theorem Rank.join_spanned (r : Rank α) {A B : Family α} (xs : List α)
    (cover : ∀ e, B e → e ∈ xs) (h : ∀ e, B e → r.spans A e) :
    r (join A B) = r A := by
  classical
  let ys := xs.filter fun e => decide (B e)
  have sub : incl (join A B) (join A (fun e => e ∈ ys)) := by
    rintro e (ha|hb)
    · exact Or.inl ha
    · exact Or.inr (List.mem_filter.mpr ⟨cover e hb,decide_eq_true hb⟩)
  have h' := r.mono sub
  rw [r.rank_of_spanned A ys
    (fun e he => h e (of_decide_eq_true (List.mem_filter.mp he).2))] at h'
  exact Nat.le_antisymm h' (r.mono (fun _ ha => Or.inl ha))

variable {inc : α → ν → Prop} {edges : List α} {S : Family α} {v : ν}

def priorRigid (r : Rank α) (inc : α → ν → Prop) (S : Family α) (v : ν) : Prop :=
  ∀ e, neighborsClique inc S v e → r.spans (removeVertex inc S v) e

theorem LowRules.four_closed {r : Rank α} (rules : LowRules r inc edges)
    (nd : edges.Nodup) (allEdges : ∀ e, e ∈ edges)
    (four : degree inc edges S v = 4) (closed : priorRigid r inc S v) :
    r S = r (removeVertex inc S v) + 3 := by
  obtain ⟨z,hz,hv⟩ := exists_spoke four
  have three : degree inc edges (erase S z) v = 3 := by
    have eq : (fun e => erase S z e ∧ inc e v) = erase (fun e => S e ∧ inc e v) z := by
      funext e
      exact propext ⟨fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩,
        fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩⟩
    have h := count_erase_one edges nd (fun e => S e ∧ inc e v) z (allEdges z) ⟨hz,hv⟩
    unfold degree at *
    rw [eq]
    omega
  have h3 := rules.zeroExtension (erase S z) v (by omega)
  rw [three,spoke_removed hv] at h3
  have lower := r.mono (show incl (erase S z) S from fun _ h => h.1)
  have oldSub : incl (removeVertex inc S v) (erase S z) := by
    intro e he
    exact ⟨he.1,fun h => he.2 (h.symm ▸ hv)⟩
  have j : r (join (erase S z) (neighborsClique inc S v)) = r (erase S z) :=
    r.join_spanned edges (fun e _ => allEdges e)
      (fun e he => r.spans_mono oldSub (closed e he))
  have sub : incl S (add (join (erase S z) (neighborsClique inc S v)) z) := by
    intro e he
    exact (incl_erase_add S z e he).imp_left Or.inl
  have upper := r.mono sub
  have circ := rules.circuit S v four z hz hv
  unfold Rank.spans at circ
  rw [circ,j] at upper
  omega

theorem LowRules.four_open {r : Rank α} (rules : LowRules r inc edges)
    (four : degree inc edges S v = 4) (openPair : ¬ priorRigid r inc S v) :
    r S = r (removeVertex inc S v) + 4 := by
  apply Classical.byContradiction
  intro hn
  apply openPair
  intro e he
  apply Classical.byContradiction
  intro hs
  exact hn (rules.oneExtension S v four e he hs)

/-- Full graph rank agreement at degrees at most four. The last premise
before S,v is agreement on isolated-vertex graphs, the input from the
first-failure induction. Specializing inc and edges to touches and listing
gives exactly the small hypothesis of Graver.witness. -/
theorem lowDegreeAgreement {s t : Rank α}
    (left : LowRules s inc edges) (right : LowRules t inc edges)
    (nd : edges.Nodup) (allEdges : ∀ e, e ∈ edges)
    (isolated : ∀ A v, (∀ e, A e → ¬ inc e v) → s A = t A)
    (S : Family α) (v : ν) (small : degree inc edges S v ≤ 4) : s S = t S := by
  have old := isolated (removeVertex inc S v) v (fun _ h => h.2)
  by_cases four : degree inc edges S v = 4
  · have eq : priorRigid s inc S v ↔ priorRigid t inc S v := by
      have pair (e : α) (he : neighborsClique inc S v e) :
          s.spans (removeVertex inc S v) e ↔ t.spans (removeVertex inc S v) e := by
        have h' := isolated (add (removeVertex inc S v) e) v (by
          rintro x (hx|rfl)
          · exact hx.2
          · exact he.1)
        unfold Rank.spans
        rw [old,h']
      exact ⟨fun h e he => (pair e he).mp (h e he),
        fun h e he => (pair e he).mpr (h e he)⟩
    by_cases rigid : priorRigid s inc S v
    · rw [left.four_closed nd allEdges four rigid,
        right.four_closed nd allEdges four (eq.mp rigid),old]
    · rw [left.four_open four rigid,right.four_open four (mt eq.mpr rigid),old]
  · rw [left.zeroExtension S v (by omega),right.zeroExtension S v (by omega),old]

end Retention
end Graver.Spokes


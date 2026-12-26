import Std

/-!
# Counting rigid bodies (Lemmas 5.1, 5.2 and Proposition 8.3)

This file proves the numerical deductions from the body and stress
decomposition. Rank identities use additive forms throughout, so truncated
natural subtraction cannot mask a missing bound. The geometric inputs and
the incidence data are explicit hypotheses.
-/

set_option autoImplicit false
namespace Graver.Spokes.BodyCounts

variable {α : Type}

/-- The sum of a natural-valued statistic over a list. -/
def total (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

/-- Rank data for a subfamily of bodies all containing one vertex.
s counts bodies, p counts excess incidences of edges, h counts distinct
vertices and t counts body-vertex incidences. The union has rank r.
The three implications for s ≥ 2 are respectively the incidence count
using two-thinness, the stress decomposition, and nonrigidity of the
union of distinct maximal bodies. -/
structure Through where
  s : Nat
  p : Nat
  h : Nat
  t : Nat
  r : Nat
  trivialExcess : s ≤ 1 → p = 0
  incidence : 2 ≤ s → t + 1 = h + p + s
  splitRank : 2 ≤ s → r + 6*s + p = 3*t
  nonrigid : 2 ≤ s → r + 7 ≤ 3*h

/-- The incident inequality in Lemma 5.1. -/
theorem through_bound (v : Through) (hs : 2 ≤ v.s) :
    2*v.p + 4 ≤ 3*v.s := by
  have count := v.incidence hs
  have rank := v.splitRank hs
  have cap := v.nonrigid hs
  omega

/-- The rank formula before and after deleting v, with truncated
four-cliques retained in the accounting. "bodyRank" and "excess"
are the surviving contributions, "free" counts surviving uncovered edges,
and u counts uncovered edges incident to v. -/
structure Deletion where
  v : Through
  u : Nat
  before : Nat
  after : Nat
  bodyRank : Nat
  excess : Nat
  free : Nat
  beforeRank : before + excess + v.p = free + u + bodyRank + 3*v.s
  afterRank : after + excess = free + bodyRank

def Deletion.loss (D : Deletion) : Nat := D.before - D.after

theorem loss_exact (D : Deletion) : D.loss + D.v.p = 3*D.v.s + D.u := by
  have h₁ := D.beforeRank
  have h₂ := D.afterRank
  have cap : D.v.p ≤ 3*D.v.s := by
    by_cases hs : 2 ≤ D.v.s
    · have h := through_bound D.v hs
      omega
    · have h := D.v.trivialExcess (by omega)
      omega
  unfold Deletion.loss
  omega

theorem loss_lower (D : Deletion) (hs : 2 ≤ D.v.s) :
    3*D.v.s + 4 + 2*D.u ≤ 2*D.loss := by
  have bound := through_bound D.v hs
  have eq := loss_exact D
  omega

theorem loss_seven (D : Deletion) (hs : 2 ≤ D.v.s) (hu : 4 ≤ D.v.s + D.u) :
    7 ≤ D.loss := by
  have low := loss_lower D hs
  omega

theorem loss_eight (D : Deletion) (hs : 2 ≤ D.v.s) (hu : 5 ≤ D.v.s + D.u) :
    8 ≤ D.loss := by
  have low := loss_lower D hs
  omega

theorem loss_three_bodies (D : Deletion) (hs : 3 ≤ D.v.s) (hu : 1 ≤ D.u) :
    8 ≤ D.loss := by
  have low := loss_lower D (by omega)
  omega

/-- Rank-four case in Proposition 8.3. At least one incident body,
four slots and an upper bound of six force exactly one body and three
uncovered edges. -/
theorem rank_four_case (D : Deletion) (hs : 1 ≤ D.v.s)
    (hu : 4 ≤ D.v.s + D.u) (cap : D.loss ≤ 6) :
    D.v.s = 1 ∧ D.u = 3 ∧ D.loss = 6 := by
  have small : D.v.s ≤ 1 := by
    apply Nat.le_of_not_lt
    intro many
    have large := loss_seven D many hu
    omega
  have h := D.v.trivialExcess small
  have eq := loss_exact D
  omega

/-- At the zero-evaluation anchor the five required slots must all be
uncovered if the generator has only five edges there. -/
theorem rank_three_zero (D : Deletion) (hu : 5 ≤ D.v.s + D.u)
    (cap : D.loss ≤ 5) : D.v.s = 0 ∧ D.u = 5 ∧ D.loss = 5 := by
  have small : D.v.s ≤ 1 := by
    apply Nat.le_of_not_lt
    intro many
    have large := loss_eight D many hu
    omega
  have h := D.v.trivialExcess small
  have eq := loss_exact D
  omega

/-- The remaining anchors must have degree at least eight. -/
theorem rank_three_nonzero (D : Deletion) (deg : Nat) (hs : 2 ≤ D.v.s)
    (hu : 5 ≤ D.v.s + D.u) (generator : D.loss ≤ deg) : 8 ≤ deg :=
  Nat.le_trans (loss_eight D hs hu) generator

/-- Generator chosen at another active label uses at most deg - 1 bars
at this active label. -/
theorem recipient_degree (D : Deletion) (deg : Nat) (hs : 3 ≤ D.v.s)
    (hu : 1 ≤ D.u) (generator : D.loss + 1 ≤ deg) : 9 ≤ deg := by
  have h := loss_three_bodies D hs hu
  omega

/-! ## Five-column variation

The enlarged family carries three types of incidences. Each body has
its private labels and all its shared labels. Among the private labels,
only those participating in an original dependence must be in N.
The shared incidence table regroups occurrences by vertex. The excess
tokens count a repeated edge once per copy beyond its first.
-/

variable {β : Type}

structure Body (α : Type) where
  privateLabels : List α
  sharedLabels : List α
  usedPrivate : List α
  part : usedPrivate.Sublist privateLabels
  supports : 5 ≤ usedPrivate.length + sharedLabels.length

def Body.size (B : Body α) : Nat := B.privateLabels.length + B.sharedLabels.length
def Body.includes (B : Body α) (a : α) : Prop := a ∈ B.privateLabels ∨ a ∈ B.sharedLabels

structure Shared (α β : Type) where
  label : α
  data : Through
  shared : 2 ≤ data.s
  excessAt : List β
  degreeExcess : excessAt.length = data.p

def Shared.copies (L : Shared α β) : List α := List.replicate L.data.s L.label

/-- Labels can repeat in the incidence lists. Permutation hypotheses
associate the same incidences grouped in different orders. Private
contributions are a sublist of some ordering of the five-set. -/
structure Enlarged (N : List α) (β : Type) where
  bodies : List (Body α)
  shared : List (Shared α β)
  excess : List β
  rank : Nat
  covers : ∀ a ∈ N, ∃ X ∈ bodies, X.includes a
  privateBudget : ∃ ns, ns.Perm N ∧ (bodies.flatMap Body.usedPrivate).Sublist ns
  incidence : (bodies.flatMap Body.sharedLabels).Perm (shared.flatMap Shared.copies)
  twice : (shared.flatMap Shared.excessAt).Perm (excess ++ excess)
  splitRank : rank + 6*bodies.length + excess.length = 3*total Body.size bodies
  completeBound : rank + 6 ≤ 3*((bodies.flatMap Body.privateLabels).length + shared.length)

theorem contributions (xs : List (Body α)) :
    5*xs.length ≤ (xs.flatMap Body.usedPrivate).length +
      (xs.flatMap Body.sharedLabels).length := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    have h := X.supports
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

theorem sizes (xs : List (Body α)) :
    total Body.size xs = (xs.flatMap Body.privateLabels).length +
      (xs.flatMap Body.sharedLabels).length := by
  induction xs with
  | nil => rfl
  | cons X xs ih =>
    simp only [total, Body.size, List.flatMap_cons, List.length_append] at *
    omega

/-- Sum the incident inequalities. The common denominator is four,
so the result has no division or rounding. -/
theorem sum_incident (xs : List (Shared α β)) :
    5*(xs.flatMap Shared.copies).length + 12*xs.length +
      2*(xs.flatMap Shared.excessAt).length ≤ 12*(xs.flatMap Shared.copies).length := by
  induction xs with
  | nil => simp
  | cons L xs ih =>
    have h := through_bound L.data L.shared
    have h' := L.shared
    have d : L.copies.length = L.data.s := List.length_replicate
    have p := L.degreeExcess
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

variable {N : List α}

/-- The support requirement gives 5b ≤ 5 + sum d_v. -/
theorem support_bound (F : Enlarged N β) (size : N.length = 5) :
    5*F.bodies.length ≤ 5 + (F.shared.flatMap Shared.copies).length := by
  obtain ⟨ns,hp,hs⟩ := F.privateBudget
  have h₁ := hp.length_eq
  have h₂ := hs.length_le
  have h₃ := contributions F.bodies
  have h₄ := F.incidence.length_eq
  omega

/-- The rank comparison and through-vertex bounds give
5 sum d_v ≤ 24 (b-1). -/
theorem rank_bound (F : Enlarged N β) :
    5*(F.shared.flatMap Shared.copies).length + 24 ≤ 24*F.bodies.length := by
  have h₁ := F.splitRank
  have h₂ := F.completeBound
  have h₃ := F.incidence.length_eq
  have h₄ := F.twice.length_eq
  rw [List.length_append] at h₄
  have h₅ := sizes F.bodies
  have h₆ := sum_incident F.shared
  omega

theorem one_body (F : Enlarged N β) (size : N.length = 5) :
    F.bodies.length = 1 := by
  have h₁ := support_bound F size
  have h₂ := rank_bound F
  omega

/-- The five-set is contained in a single member of the enlarged family. -/
theorem common_body (F : Enlarged N β) (size : N.length = 5) :
    ∃ X ∈ F.bodies, ∀ a ∈ N, X.includes a := by
  obtain ⟨X,hX⟩ := List.length_eq_one_iff.mp (one_body F size)
  refine ⟨X, by simp [hX], ?_⟩
  intro a ha
  obtain ⟨Y,hY,hy⟩ := F.covers a ha
  rw [hX,List.mem_singleton] at hY
  exact hY ▸ hy


private theorem subset_size {xs ys : List α} (hx : xs.Nodup) (h : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hx
    have mem : x ∈ ys := h (List.mem_cons_self ..)
    have sub : xs ⊆ ys.erase x := by
      intro a ha
      have ne : a ≠ x := fun he => hn (he ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem _ ha))
    have small := ih hd sub
    have pos : 0 < ys.length := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at small
    rw [List.length_cons]
    omega

private theorem exhaust {xs ys : List α} (hx : xs.Nodup) (h : xs ⊆ ys)
    (card : ys.length ≤ xs.length) : ys ⊆ xs := by
  intro z hz
  apply Classical.byContradiction
  intro hn
  have sub : z :: xs ⊆ ys := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact hz
    · exact h hm
  have bound := subset_size (List.nodup_cons.mpr ⟨hn,hx⟩) sub
  rw [List.length_cons] at bound
  omega

/-- Rank-three case of Proposition 8.3. The lists old and flat are the
neighbors of a in F and in E respectively. Each anchor needs five slots
because no pair of B is in E. At nonzero evaluations the circuit
argument supplies two bodies. At an active label there are three bodies
and at least one uncovered bar once a is known to have zero evaluation.
All degree bounds concern the original graph. -/
theorem two_sixes {A B old flat : List α} {a : α} (ha : a ∈ A)
    (five : B.length = 5) (simple : B.Nodup)
    (oldFive : old.length = 5) (oldSimple : old.Nodup)
    (D : α → Deletion) (deg : α → Nat) (atSix : deg a = 6)
    (nonzero active : α → Prop)
    (separate : ∀ x ∈ A, ∀ y ∈ A, ¬nonzero x → ¬nonzero y → x = y)
    (slots : ∀ x ∈ A, 5 ≤ (D x).v.s + (D x).u)
    (covered : ∀ x ∈ A, nonzero x → 2 ≤ (D x).v.s)
    (generated : ∀ x ∈ A, nonzero x → (D x).loss ≤ deg x)
    (omitA : ¬nonzero a → (D a).loss ≤ 5)
    (oldSub : old ⊆ flat) (cross : B ⊆ flat)
    (allFree : (D a).v.s = 0 → flat.length = (D a).u)
    (two : ∃ b ∈ B, ∃ c ∈ B, b ≠ c ∧ active b ∧ active c)
    (activeFacts : ¬nonzero a → ∀ b ∈ B, active b →
      3 ≤ (D b).v.s ∧ 1 ≤ (D b).u ∧ (D b).loss + 1 ≤ deg b) :
    (∀ z, z ∈ old ↔ z ∈ B) ∧
    (∀ x ∈ A, x ≠ a → 8 ≤ deg x) ∧
    (∃ b ∈ B, ∃ c ∈ B, b ≠ c ∧ 9 ≤ deg b ∧ 9 ≤ deg c) := by
  have high (x : α) (hx : x ∈ A) (hn : nonzero x) : 8 ≤ deg x :=
    rank_three_nonzero (D x) (deg x) (covered x hx hn) (slots x hx)
      (generated x hx hn)
  have za : ¬nonzero a := by
    intro hn
    have bound := high a ha hn
    omega
  obtain ⟨hs,hu,_⟩ := rank_three_zero (D a) (slots a ha) (omitA za)
  have size := (allFree hs).trans hu
  have subB := exhaust simple cross (by omega)
  have subOld := exhaust oldSimple oldSub (by omega)
  have nine (b : α) (hb : b ∈ B) (hn : active b) : 9 ≤ deg b := by
    obtain ⟨s,u,g⟩ := activeFacts za b hb hn
    exact recipient_degree (D b) (deg b) s u g
  obtain ⟨b,hb,c,hc,ne,p,q⟩ := two
  refine ⟨fun z => ⟨fun h => subB (oldSub h), fun h => subOld (cross h)⟩,
    ?_, b,hb,c,hc,ne,nine b hb p,nine c hc q⟩
  intro x hx ne
  exact high x hx (Classical.byContradiction fun hn => ne (separate x hx a ha hn za))

end Graver.Spokes.BodyCounts


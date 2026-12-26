import Graver.Low

/-! # Five spokes on actual graph edges

The old labels are the ordered neighbor set. The relative rank is the
rank on old pairs and spokes contracted by the actual vertex deletion.
-/

noncomputable section
namespace Graver.Comparison
open Spokes Finset Complete
open scoped Classical
variable {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n}

structure Fan (G : Family (Graver.Edge n)) (v : Fin n) where
  label : Vertex ≃o ↥(neighbors G v)
  pole : Vertex → Graver.Edge n
  mem : ∀ i, G (pole i)
  center : ∀ i, touches (pole i) v
  tip : ∀ i, Zero.other v (pole i) = (label i).val

theorem getFan (five : valence G v = 5) : Nonempty (Fan G v) := by
  let a := (neighbors G v).orderIsoOfFin (show (neighbors G v).card = 5 by rw [card_neighbors,five])
  have hx (i : Vertex) : ∃ e, G e ∧ touches e v ∧ Zero.other v e = (a i).val := by
    obtain ⟨ne,e,he,ht,hj⟩ := (One.graph_adj G _ _).mp (a i).property
    refine ⟨e,he,ht,?_⟩
    unfold Zero.other
    unfold touches at ht hj
    split <;> omega
  choose f hf hc hj using hx
  exact ⟨a,f,hf,hc,hj⟩

namespace Fan
variable (D : Fan G v)

def atLabel (i : Vertex) : Fin n := (D.label i).val
theorem injective : Function.Injective D.atLabel :=
  fun _ _ h => D.label.injective (Subtype.ext h)
theorem at_mem (i) : D.atLabel i ∈ neighbors G v := (D.label i).property
theorem at_ne (i) : D.atLabel i ≠ v := Zero.other_ne (D.center i) |>.imp <| by
  intro h
  exact (D.tip i).trans h

theorem at_onto (i : Fin n) (h : i ∈ neighbors G v) : ∃ j, D.atLabel j = i :=
  ⟨D.label.symm ⟨i,h⟩,congrArg Subtype.val (D.label.apply_symm_apply _)⟩

def pair (e : Spokes.Pair) : Graver.Edge n :=
  ⟨(D.atLabel e.lo,D.atLabel e.hi),D.label.strictMono e.ordered⟩

def encode : Spokes.Edge → Graver.Edge n
  | .old e => D.pair e
  | .spoke i => D.pole i

def pull (A : Family Spokes.Edge) : Family (Graver.Edge n) :=
  liftEdges (without G v) D.encode A

def rel (r : Spokes.Rank (Graver.Edge n)) := relative r (without G v) D.encode

theorem pair_on (e : Spokes.Pair) : onSet (neighbors G v) (D.pair e) :=
  ⟨D.at_mem _,D.at_mem _⟩

theorem pair_onto {e : Graver.Edge n} (h : onSet (neighbors G v) e) :
    ∃ f, D.pair f = e := by
  obtain ⟨i,hi⟩ := D.at_onto _ h.1
  obtain ⟨j,hj⟩ := D.at_onto _ h.2
  have lt : i < j := by
    apply D.label.lt_iff_lt.mp
    change D.atLabel i < D.atLabel j
    rw [hi,hj]
    exact e.property
  exact ⟨⟨i,j,lt⟩,Subtype.ext (Prod.ext hi hj)⟩

theorem pole_inj : Function.Injective D.pole := by
  intro i j e
  apply D.injective
  exact (D.tip i).symm.trans ((congrArg (Zero.other v) e).trans (D.tip j))

theorem pole_onto {e : Graver.Edge n} (h : G e) (t : touches e v) :
    ∃ i, D.pole i = e := by
  have oth : touches e (Zero.other v e) := by unfold Zero.other; split <;> simp [touches]
  have hem : Zero.other v e ∈ neighbors G v :=
    (One.graph_adj _ _ _).mpr ⟨(Zero.other_ne t).symm,e,h,t,oth⟩
  obtain ⟨i,hi⟩ := D.at_onto _ hem
  exact ⟨i,Zero.other_inj (D.center _) t ((D.tip i).trans hi)⟩

theorem pull_star : D.pull star = G := by
  funext e
  apply propext
  constructor
  · rintro (h | ⟨(_|i),hi,rfl⟩)
    · exact h.1
    · exact False.elim hi
    · exact D.mem i
  · intro h
    by_cases t : touches e v
    · obtain ⟨i,hi⟩ := D.pole_onto h t
      exact .inr ⟨.spoke i,trivial,hi⟩
    exact .inl ⟨h,t⟩

theorem pull_clique : D.pull clique = filled G v := by
  funext e
  apply propext
  constructor
  · rintro (h | ⟨(f|_),hi,rfl⟩)
    · exact .inl h
    · exact .inr (D.pair_on f)
    · exact False.elim hi
  · rintro (h|h)
    · exact .inl h
    obtain ⟨f,hf⟩ := D.pair_onto h
    exact .inr ⟨.old f,trivial,hf⟩


theorem rel_star (r : Spokes.Rank (Graver.Edge n)) :
    D.rel r star = r G - r (without G v) := by
  change r (D.pull star) - _ = _
  rw [D.pull_star]

theorem rel_clique (r : Spokes.Rank (Graver.Edge n)) :
    D.rel r clique = r (filled G v) - r (without G v) := by
  change r (D.pull clique) - _ = _
  rw [D.pull_clique]

theorem pull_one (e : Spokes.Pair) :
    D.pull (one (.old e)) = add (without G v) (D.pair e) := by
  funext f
  simp [pull,liftEdges,one,add,nullSet,encode,eq_comm]

theorem pull_two (e f : Spokes.Pair) :
    D.pull (two (.old e) (.old f)) = add (add (without G v) (D.pair e)) (D.pair f) := by
  funext g
  simp [pull,liftEdges,two,one,add,nullSet,encode,eq_comm,or_and_right,exists_or,or_assoc]

theorem quartets_move (r : Spokes.Rank (Graver.Edge n)) (five : valence G v = 5)
    (moves : ∀ T ⊆ neighbors G v, T.card = 4 →
      ∃ e, onSet T e ∧ ¬ r.spans (without G v) e) :
    ¬ ClosedFour (D.rel r) := by
  rintro ⟨a,ha⟩
  have count : ((neighbors G v).erase (D.atLabel a)).card = 4 := by
    rw [card_erase_of_mem (D.at_mem a),card_neighbors,five]
  obtain ⟨e,he,hm⟩ := moves _ (erase_subset _ _) count
  obtain ⟨f,rfl⟩ := D.pair_onto (e:=e) ⟨(mem_erase.mp he.1).2,(mem_erase.mp he.2).2⟩
  have miss : ¬ f.hits a := by
    rintro (hl|hh)
    · exact (mem_erase.mp he.1).1 (congrArg D.atLabel hl)
    · exact (mem_erase.mp he.2).1 (congrArg D.atLabel hh)
  have sub : incl (one (.old f)) (quartet a) := by
    rintro _ (h|rfl)
    · exact False.elim h
    exact miss
  have h := (D.rel r).mono sub
  rw [ha] at h
  change r (D.pull (one (.old f))) - _ ≤ 0 at h
  rw [D.pull_one] at h
  exact hm (le_antisymm (by omega) (r.self_le _ _))

end Fan

/-- The only two cofactor extension inputs, in actual graph rank
notation. Each pair of bars in the double-V input is tested separately. -/
def twoMore (D : Fan G v) (e f : Spokes.Pair) : Prop :=
  cofactor n (add (add (without G v) (D.pair e)) (D.pair f)) = cofactor n (without G v) + 2

structure XandV : Prop where
  x : ∀ {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n} (D : Fan G v) (e f : Spokes.Pair),
    twoMore D e f → Spokes.Disjoint e f → cofactor n G = cofactor n (without G v) + 5
  doubleV : ∀ {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n} (D : Fan G v)
    (e f e' f' : Spokes.Pair) (a b : Vertex), twoMore D e f → twoMore D e' f' →
    Vee e f a → Vee e' f' b → a ≠ b → cofactor n G = cofactor n (without G v) + 5

theorem two_more (D : Fan G v) (e f : Spokes.Pair)
    (h : IndependentTwo (D.rel (cofactor n)) e f) : twoMore D e f := by
  change cofactor n (D.pull (two (.old e) (.old f))) - _ = 2 at h
  rw [D.pull_two] at h
  unfold twoMore
  omega

theorem five_gain (ext : XandV) (five : valence G v = 5)
    (gain : cofactor n (without G v) + 2 ≤ cofactor n (filled G v))
    (moves : ∀ T ⊆ neighbors G v, T.card = 4 →
      ∃ e, onSet T e ∧ ¬ (cofactor n).spans (without G v) e) :
    cofactor n G = cofactor n (without G v) + 5 := by
  obtain ⟨D⟩ := getFan five
  have hg : 2 ≤ D.rel (cofactor n) clique := by rw [D.rel_clique];omega
  rcases select_replacement hg (D.quartets_move _ five moves) with
    ⟨e,f,hi,hd⟩ | ⟨e,f,e',f',a,b,hi,hj,hv,hw,hne⟩
  · exact ext.x D e f (two_more D e f hi) hd
  · exact ext.doubleV D e f e' f' a b (two_more D e f hi) (two_more D e' f' hj) hv hw hne

end Graver.Comparison

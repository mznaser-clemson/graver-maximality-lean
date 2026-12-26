import Graver.Comparison.Fan

/-! # Local rank table for an actual degree-five vertex -/
noncomputable section
namespace Graver.Comparison
open Spokes Finset Complete
open scoped Classical
variable {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n}
namespace Fan

def carrier (S : Finset Vertex) : Family Spokes.Edge
  | .old _ => False
  | .spoke i => i ∈ S

theorem four_eq (a : Vertex) : star4 a = carrier (univ.erase a) := by
  funext e
  cases e <;> simp [carrier,star4]

theorem three_eq (a b : Vertex) : star3 a b = carrier ((univ.erase a).erase b) := by
  funext e
  cases e <;> simp [carrier,star3,and_comm]

variable (D : Fan G v)
theorem carrier_mem {S : Finset Vertex} {e : Graver.Edge n} :
    D.pull (carrier S) e ↔ without G v e ∨ ∃ i ∈ S, D.pole i = e := by
  constructor
  · rintro (h|⟨(_|i),hi,h⟩)
    · exact .inl h
    · exact False.elim hi
    exact .inr ⟨i,hi,h⟩
  · rintro (h|⟨i,hi,h⟩)
    · exact .inl h
    exact .inr ⟨.spoke i,hi,h⟩

theorem carrier_degree (S : Finset Vertex) :
    valence (D.pull (carrier S)) v = S.card := by
  rw [incidence]
  have h : (univ.filter (fun e => D.pull (carrier S) e ∧ touches e v)) = S.image D.pole := by
    ext e
    simp only [mem_filter,mem_univ,true_and,D.carrier_mem,mem_image]
    constructor
    · rintro ⟨h,ht⟩
      exact h.resolve_left (fun hn => hn.2 ht)
    · rintro ⟨i,hi,rfl⟩
      exact ⟨.inr ⟨i,hi,rfl⟩,D.center i⟩
  rw [h,card_image_of_injective _ D.pole_inj]

theorem carrier_old (S : Finset Vertex) :
    removeVertex touches (D.pull (carrier S)) v = without G v := by
  funext e
  apply propext
  constructor
  · rintro ⟨h,t⟩
    rcases D.carrier_mem.mp h with g|⟨i,hi,rfl⟩
    · exact g
    exact (t (D.center i)).elim
  · exact fun h => ⟨.inl h,h.2⟩

theorem degree_four (a : Vertex) : valence (D.pull (star4 a)) v = 4 := by
  rw [four_eq,D.carrier_degree,card_erase_of_mem (mem_univ a)]
  rfl

theorem tip_touch (i : Vertex) : touches (D.pole i) (D.atLabel i) := by
  change touches _ (D.label i).val
  rw [← D.tip i]
  unfold Zero.other
  split <;> simp [touches]

theorem neighbor_pair (a : Vertex) (e : Spokes.Pair) :
    neighborsClique touches (D.pull (star4 a)) v (D.pair e) ↔ ¬ e.hits a := by
  have forward (i : Vertex) (h : adjacent touches (D.pull (star4 a)) v (D.atLabel i)) :
      i ≠ a := by
    obtain ⟨ne,f,hf,ht,hj⟩ := h
    have eq : Zero.other v f = D.atLabel i := by
      unfold Zero.other
      unfold touches at ht hj
      split <;> omega
    rw [four_eq] at hf
    rcases D.carrier_mem.mp hf with ho|⟨j,hmem,rfl⟩
    · exact (ho.2 ht).elim
    exact D.injective ((D.tip j).symm.trans eq) ▸ (mem_erase.mp hmem).1
  have back (i : Vertex) (h : i ≠ a) :
      adjacent touches (D.pull (star4 a)) v (D.atLabel i) :=
    ⟨(D.at_ne i).symm,D.pole i,.inr ⟨.spoke i,h,rfl⟩,D.center i,D.tip_touch i⟩
  constructor
  · intro h
    exact not_or.mpr ⟨forward e.lo (h.2 _ (.inl rfl)),forward e.hi (h.2 _ (.inr rfl))⟩
  · intro h
    refine ⟨fun t => off_neighbors (inside (D.pair_on e) t),?_⟩
    rintro _ (rfl|rfl)
    · exact back e.lo (fun he => h (.inl he))
    · exact back e.hi (fun he => h (.inr he))

theorem one_rule {r : Spokes.Rank (Graver.Edge n)} (rules : LowRules r touches (listing n))
    (e : Spokes.Pair) (a : Vertex) (miss : ¬ e.hits a)
    (one : D.rel r (Spokes.one (.old e)) = 1) : D.rel r (star4 a) = 4 := by
  change r (D.pull (Spokes.one (.old e))) - _ = 1 at one
  rw [D.pull_one] at one
  have old : removeVertex touches (D.pull (star4 a)) v = without G v := by
    rw [four_eq,D.carrier_old]
  have eq := rules.oneExtension _ _ (D.degree_four a) _ ((D.neighbor_pair a e).mpr miss)
    (by rw [old]; unfold Spokes.Rank.spans;omega)
  rw [old] at eq
  change r (D.pull (star4 a)) - _ = 4
  omega


theorem pull_add (A : Family Spokes.Edge) (e : Spokes.Edge) :
    D.pull (add A e) = add (D.pull A) (D.encode e) := by
  funext f
  simp [pull,liftEdges,add,or_and_right,exists_or,or_assoc,eq_comm]

theorem basic {r : Spokes.Rank (Graver.Edge n)} (rules : LowRules r touches (listing n)) :
    Basic (D.rel r) := by
  constructor
  · intro a b ne
    rw [three_eq]
    let M := (univ.erase a).erase b
    have d : degree touches (listing n) (D.pull (carrier M)) v = 3 := by
      change valence _ v = 3
      rw [D.carrier_degree,show M = _ from rfl,
        card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ b⟩),card_erase_of_mem (mem_univ a)]
      rfl
    have eq := rules.zeroExtension _ _ d.le
    rw [d,D.carrier_old] at eq
    change r (D.pull (carrier M)) - _ = 3
    omega
  · intro a b ne
    let K := D.pull (star4 a)
    let H := join (quartet a) (star3 a b)
    have k : incl K G := by
      rintro _ (h|⟨(_|i),h,rfl⟩)
      · exact h.1
      · exact False.elim h
      exact D.mem i
    have sub : incl (join (Spokes.erase K (D.pole b)) (neighborsClique touches K v))
        (D.pull H) := by
      rintro e (⟨h,hne⟩|h)
      · rcases h with h|⟨(_|i),hi,rfl⟩
        · exact .inl h
        · exact False.elim hi
        exact .inr ⟨.spoke i,.inr ⟨hi,fun he => hne (congrArg D.pole he)⟩,rfl⟩
      · have near (i : Fin n) (t : touches e i) : i ∈ neighbors G v := by
          obtain ⟨hn,f,hf,hv,hi⟩ := h.2 _ t
          exact (One.graph_adj G _ _).mpr ⟨hn,f,k f hf,hv,hi⟩
        obtain ⟨f,hf⟩ := D.pair_onto (e:=e) ⟨near _ (.inl rfl),near _ (.inr rfl)⟩
        subst e
        exact .inr ⟨.old f,.inl ((D.neighbor_pair a f).mp h),rfl⟩
    have eq := r.spans_mono sub (rules.circuit K v (D.degree_four a) (D.pole b)
      (.inr ⟨.spoke b,ne.symm,rfl⟩) (D.center b))
    change r (D.pull (add H (.spoke b))) - r (without G v) = r (D.pull H) - r (without G v)
    rw [D.pull_add]
    exact congrArg (fun m => m - r (without G v)) eq

theorem extensions (ext : XandV) : Extensions (D.rel (cofactor n)) := by
  refine ⟨D.one_rule (cofactor_rules n),?_,?_⟩
  · intro e f h d
    rw [D.rel_star,ext.x D e f (two_more D e f h) d]
    omega
  · intro e f e' f' a b h h' ve vf ne
    rw [D.rel_star,ext.doubleV D e f e' f' a b (two_more D e f h) (two_more D e' f' h') ve vf ne]
    omega

theorem table (ext : XandV) : GainTable (D.rel (cofactor n)) :=
  fiveSpokes (D.basic (cofactor_rules n)) (D.extensions ext)

end Fan

/-- At old gain zero or one, restoring the star implies all old pairs. -/
theorem small_gain_span (ext : XandV) (five : valence G v = 5)
    (small : cofactor n (filled G v) ≤ cofactor n (without G v) + 1)
    (e : Graver.Edge n) (he : onSet (neighbors G v) e) : (cofactor n).spans G e := by
  obtain ⟨D⟩ := getFan five
  obtain ⟨f,rfl⟩ := D.pair_onto he
  have h := (D.table ext).spans (by rw [D.rel_clique];omega) f
  change cofactor n (D.pull (add star (.old f))) - cofactor n (without G v) =
    cofactor n (D.pull star) - cofactor n (without G v) at h
  rw [D.pull_add,D.pull_star] at h
  have le : cofactor n (without G v) ≤ cofactor n G := (cofactor n).mono (fun _ h => h.1)
  change cofactor n (add G (D.encode (.old f))) = cofactor n G
  have := (cofactor n).self_le G (D.encode (.old f))
  omega

theorem triangle_free_gain (ext : XandV) (five : valence G v = 5)
    (gain : cofactor n (without G v) + 2 ≤ cofactor n (filled G v))
    (no : ∀ T ⊆ neighbors G v, T.card = 3 →
      ∃ e, onSet T e ∧ ¬ (cofactor n).spans (without G v) e) :
    cofactor n G = cofactor n (without G v) + 5 := by
  apply five_gain ext five gain
  intro T sub four
  obtain ⟨U,hu,three⟩ := exists_subset_card_eq (s:=T) (n:=3) (by omega)
  obtain ⟨e,he,hm⟩ := no U (hu.trans sub) three
  exact ⟨e,⟨hu he.1,hu he.2⟩,hm⟩

theorem Fan.old_transfer (D : Fan G v)
    (old : ∀ A : Family (Graver.Edge n), (∀ e, A e → ¬ touches e v) →
      spatial n A ≤ cofactor n A)
    (same : spatial n (without G v) = cofactor n (without G v)) :
    OldTransfer (D.rel (spatial n)) (D.rel (cofactor n)) := by
  have le (A : Family Spokes.Edge) (sub : incl A clique) :
      D.rel (spatial n) A ≤ D.rel (cofactor n) A := by
    have iso : ∀ e, D.pull A e → ¬ touches e v := by
      rintro _ (h|⟨(f|i),hf,rfl⟩)
      · exact h.2
      · exact fun t => off_neighbors (inside (D.pair_on f) t)
      exact False.elim (sub _ hf)
    change spatial n (D.pull A) - spatial n (without G v) ≤ cofactor n (D.pull A) - cofactor n (without G v)
    rw [same]
    exact Nat.sub_le_sub_right (old _ iso) _
  let c := D.rel (cofactor n)
  have one_le (e : Spokes.Pair) : c (one (.old e)) ≤ 1 := by
    have h := c.unit nullSet (.old e)
    rw [c.zero] at h
    exact h
  have inc (e : Spokes.Pair) : incl (one (.old e)) clique := by
    rintro _ (h|rfl)
    · exact False.elim h
    trivial
  constructor
  · intro e he
    exact le_antisymm (one_le e) (he.ge.trans (le _ (inc e)))
  · intro e f h
    have sub : incl (two (.old e) (.old f)) clique := by
      rintro _ (he|rfl)
      · exact inc e _ he
      trivial
    have upper := c.unit (one (.old e)) (.old f)
    exact le_antisymm (upper.trans (Nat.add_le_add_right (one_le e) _))
      (h.ge.trans (le _ sub))

end Graver.Comparison

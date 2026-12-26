import Graver.Comparison.Drop
import Graver.Comparison.Fan

/-! # Recovering the cofactor replacements from the flat formula -/
noncomputable section
namespace Graver.Comparison
open Spokes Finset Complete Deletion
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v : Fin n}

theorem neighbor_mono (inc : incl G F) (v : Fin n) :
    neighbors G v ⊆ neighbors F v := by
  intro i hi
  obtain ⟨ne,e,he,ht,hi⟩ := (One.graph_adj G v i).mp hi
  exact (One.graph_adj F v i).mpr ⟨ne,e,inc e he,ht,hi⟩

theorem FlatFormula.restore_five (law : FlatFormula n) (five : valence G v = 5)
    (gain : cofactor n (without G v) + 2 ≤ cofactor n (filled G v))
    (moves : ∀ T ⊆ neighbors G v, T.card = 4 →
      ∃ e, onSet T e ∧ ¬ (cofactor n).spans (without G v) e) :
    cofactor n G = cofactor n (without G v) + 5 := by
  let F := cl G
  have sub : incl G F := incl_cl G
  have closed : Closed F := cl_closed G
  have eq : cofactor n F = cofactor n G := cl_eq G
  have old : incl (without G v) (without F v) := fun e h => ⟨sub _ h.1,h.2⟩
  have low := (cofactor n).mono old
  have upper := extend_size (cofactor n) (without G v) (B:=G) (fun _ h => h.1)
  have count := Graver.partition G v
  have nb := neighbor_mono sub v
  have card : (neighbors G v).card = 5 := card_neighbors.trans five
  by_cases many : 2 ≤ (through F v).card
  · have := multiple_drop law closed many
    omega
  have h := flat_drop law closed v
  by_cases zero : (through F v).card = 0
  · rw [card_eq_zero.mp zero] at h
    simp only [card_empty,sum_empty] at h
    have := card_le_card nb
    rw [card_neighbors,card_neighbors] at this
    omega
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (through F v).card = 1 by omega)
  have hit : b ∈ through F v := by rw [hb];simp
  have hv := (mem_filter.mp hit).2
  have complete := (Cone.mem.mp (mem_filter.mp hit).1).2.2.1
  have on : incl (onSet (b.erase v)) (without F v) := by
    rw [← remove_on]
    exact fun _ t => ⟨complete _ t.1,t.2⟩
  have body : b.erase v ⊆ neighbors F v := by
    intro x hx
    exact (mem_insert.mp (near hit (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  have le := card_le_card (union_subset nb body)
  rw [card_neighbors] at le
  have big := card_pos.mpr (show b.Nonempty from ⟨v,hv⟩)
  have overlap := card_union_add_card_inter (neighbors G v) (b.erase v)
  rw [card_erase_of_mem hv] at overlap
  rw [hb,card_singleton,sum_singleton] at h
  by_cases all : neighbors G v ⊆ b.erase v
  · have covered : incl (filled G v) (without F v) :=
      fun e p => p.elim (old e) (fun he => on e (Cone.on_mono all _ he))
    have := (cofactor n).mono covered
    have := card_le_card body
    rw [card_erase_of_mem hv,card_neighbors] at this
    omega
  have few : (neighbors G v ∩ b.erase v).card < 5 := by
    by_contra! large
    have same := eq_of_subset_of_card_le inter_subset_left (card.le.trans large)
    exact all (same ▸ inter_subset_right)
  apply le_antisymm (by omega)
  by_contra! miss
  obtain ⟨e,he,hm⟩ := moves _ inter_subset_left
    (show (neighbors G v ∩ b.erase v).card = 4 by omega)
  have covered : incl (add (without G v) e) (without F v) := by
    rintro a (hf|rfl)
    · exact old _ hf
    exact on _ (Cone.on_mono inter_subset_right _ he)
  have hi := (cofactor n).mono covered
  exact hm (le_antisymm (by omega) ((cofactor n).self_le _ _))


theorem full_two (D : Fan G v) {e f : Spokes.Pair} (h : twoMore D e f) :
    cofactor n (without G v) + 2 ≤ cofactor n (filled G v) := by
  rw [← h]
  apply (cofactor n).mono
  rintro _ ((h|rfl)|rfl)
  · exact .inl h
  · exact .inr (D.pair_on e)
  exact .inr (D.pair_on f)

theorem four_miss (D : Fan G v) (T : Finset (Fin n)) (sub : T ⊆ neighbors G v)
    (four : T.card = 4) (no : ∀ e, onSet T e → (cofactor n).spans (without G v) e) :
    ∃ a, ∀ e f, twoMore D e f → Vee e f a := by
  have count : (neighbors G v).card = 5 := by
    rw [← Fintype.card_coe,← Fintype.card_congr D.label.toEquiv]
    rfl
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (neighbors G v \ T).card = 1 by
    have := card_sdiff_add_card_eq_card sub
    omega)
  obtain ⟨a,ha⟩ := D.at_onto x (sdiff_subset (show x ∈ neighbors G v \ T by rw [hx];simp))
  have tip (j : Vertex) (h : j ≠ a) : D.atLabel j ∈ T := by
    by_contra miss
    have mem := mem_sdiff.mpr ⟨D.at_mem j,miss⟩
    rw [hx,mem_singleton] at mem
    exact h (D.injective (mem.trans ha.symm))
  have on (e : Spokes.Pair) (miss : ¬ e.hits a) : (cofactor n).spans (without G v) (D.pair e) :=
    no _ ⟨tip e.lo (fun h => miss (.inl h)),tip e.hi (fun h => miss (.inr h))⟩
  refine ⟨a,?_⟩
  intro e f h
  unfold twoMore at h
  have u := (cofactor n).unit (without G v) (D.pair e)
  constructor
  · by_contra miss
    have b := (cofactor n).unit (add (without G v) (D.pair e)) (D.pair f)
    rw [on e miss] at b
    omega
  · by_contra miss
    have eq := (cofactor n).spans_mono
      (show incl (without G v) (add (without G v) (D.pair e)) from fun _ t => .inl t)
      (on f miss)
    unfold Spokes.Rank.spans at eq
    omega

theorem vee_unique {a b : Vertex} {e f : Spokes.Pair} (va : Vee e f a) (vb : Vee e f b)
    (ne : e ≠ f) : a = b := by
  by_contra h
  apply ne
  rcases e with ⟨i,j,ij⟩
  rcases f with ⟨k,l,kl⟩
  simp only [Vee,Pair.hits] at va vb
  have key (x y : Vertex) (ha : x = a ∨ y = a) (hb : x = b ∨ y = b) :
      x = a ∧ y = b ∨ x = b ∧ y = a := by
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact (h (ha.symm.trans hb)).elim
    · exact .inl ⟨ha,hb⟩
    · exact .inr ⟨hb,ha⟩
    exact (h (ha.symm.trans hb)).elim
  have both : i = k ∧ j = l := by
    rcases key i j va.1 vb.1 with ⟨u,w⟩|⟨u,w⟩ <;>
      rcases key k l va.2 vb.2 with ⟨s,t⟩|⟨s,t⟩ <;> rw [u,w] at ij ⊢ <;> rw [s,t] at kl ⊢
    · exact ⟨rfl,rfl⟩
    · exact ((not_lt_of_ge ij.le) kl).elim
    · exact ((not_lt_of_ge ij.le) kl).elim
    exact ⟨rfl,rfl⟩
  obtain ⟨ik,jl⟩ := both
  subst k l
  rfl

theorem distinct (D : Fan G v) {e f : Spokes.Pair} (h : twoMore D e f) : e ≠ f := by
  rintro rfl
  have u := (cofactor n).unit (without G v) (D.pair e)
  have same := (cofactor n).spans_of_mem
    (A:=add (without G v) (D.pair e)) (e:=D.pair e) (.inr rfl)
  unfold Spokes.Rank.spans at same
  unfold twoMore at h
  omega

theorem fan_degree (D : Fan G v) : valence G v = 5 := by
  rw [← card_neighbors,← Fintype.card_coe,← Fintype.card_congr D.label.toEquiv]
  rfl

/-- The ordered body formula on flats gives both replacements. -/
theorem xandv_of_formula (law : ∀ n, FlatFormula n) : XandV := by
  constructor
  · intro n G v D e f h dis
    apply (law n).restore_five (fan_degree D) (full_two D h)
    intro T sub four
    by_contra! no
    obtain ⟨a,ha⟩ := four_miss D T sub four no
    exact dis ⟨a,ha e f h⟩
  · intro n G v D e f e' f' a b h h' va vb ne
    apply (law n).restore_five (fan_degree D) (full_two D h)
    intro T sub four
    by_contra! no
    obtain ⟨i,hi⟩ := four_miss D T sub four no
    exact ne ((vee_unique va (hi e f h) (distinct D h)).trans
      (vee_unique (hi e' f' h') vb (distinct D h')))

end Graver.Comparison

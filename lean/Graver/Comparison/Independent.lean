import Graver.Comparison.Weak

/-! # It suffices to assume the extension results on independent graphs -/
namespace Graver.Comparison
open Spokes Finset Complete
open scoped Classical
variable {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n}

/-- On an independent old graph two additional ranks are equivalent
to two independent augmentations. Each double-V choice is separate. -/
structure IndependentExtensions : Prop where
  x : ∀ {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n} (D : Fan G v) (e f : Spokes.Pair),
    cofactor n (without G v) = size (without G v) → twoMore D e f → Spokes.Disjoint e f →
    cofactor n G = size G
  doubleV : ∀ {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n} (D : Fan G v)
    (e f e' f' : Spokes.Pair) (a b : Vertex), cofactor n (without G v) = size (without G v) →
    twoMore D e f → twoMore D e' f' → Vee e f a → Vee e' f' b → a ≠ b →
    cofactor n G = size G

theorem rank_replace {A B C E : Family (Graver.Edge n)} (h : incl A B)
    (eq : cofactor n A = cofactor n B) (sub : incl A C) (le : incl C E)
    (cover : incl E (join B C)) : cofactor n E = cofactor n C := by
  have m := (cofactor n).mono (show incl A (meet B C) from fun e he => ⟨h _ he,sub _ he⟩)
  have j := (cofactor n).mono cover
  have lo := (cofactor n).mono le
  have := (cofactor n).submod B C
  omega

theorem old_basis (D : Fan G v) :
    ∃ (H : Family (Graver.Edge n)) (L : Fan H v),
      cofactor n (without H v) = size (without H v) ∧
      cofactor n (without H v) = cofactor n (without G v) ∧ cofactor n H = cofactor n G ∧
      ∀ e f, twoMore D e f → twoMore L e f := by
  obtain ⟨A,sub,eq,free,_⟩ := Graver.extend (cofactor n) (cofactor n) (without G v) nullSet
    (fun _ h => False.elim h) (cofactor n (without G v)) (by omega)
  have empty : size (nullSet : Family (Graver.Edge n)) = 0 := by
    unfold size
    rw [card_eq_zero]
    ext e
    simp [nullSet]
  rw [(cofactor n).zero,empty,zero_add,add_zero] at free
  let H : Family (Graver.Edge n) := fun e => A e ∨ G e ∧ touches e v
  have inc : incl H G := by
    rintro e (h|h)
    · exact (sub e h).1
    exact h.1
  have back : without H v = A := by
    funext e
    apply propext
    exact ⟨fun h => h.1.resolve_right (fun t => h.2 t.2),
      fun h => ⟨.inl h,(sub e h).2⟩⟩
  have neigh : neighbors G v = neighbors H v := by
    ext i
    constructor
    · intro hi
      obtain ⟨ne,e,he,hv,ht⟩ := (One.graph_adj G v i).mp hi
      exact (One.graph_adj H v i).mpr ⟨ne,e,.inr ⟨he,hv⟩,hv,ht⟩
    · intro hi
      obtain ⟨ne,e,he,hv,ht⟩ := (One.graph_adj H v i).mp hi
      exact (One.graph_adj G v i).mpr ⟨ne,e,inc _ he,hv,ht⟩
  let l : ↥(neighbors G v) ≃o ↥(neighbors H v) :=
    OrderIso.setCongr _ _ (congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) neigh)
  let L : Fan H v := ⟨D.label.trans l,D.pole,fun i => .inr ⟨D.mem i,D.center i⟩,D.center,D.tip⟩
  refine ⟨H,L,by rw [back,free],by rw [back,eq],?_,?_⟩
  · symm
    refine rank_replace sub eq (fun _ h => .inl h) inc ?_
    intro e he
    by_cases t : touches e v
    · exact .inr (.inr ⟨he,t⟩)
    exact .inl ⟨he,t⟩
  · intro e f h
    unfold twoMore at h ⊢
    rw [back,eq]
    change cofactor n (add (add A (D.pair e)) (D.pair f)) = _
    refine Eq.trans (Eq.symm (rank_replace sub eq (fun _ h => .inl (.inl h)) ?_ ?_)) h
    · rintro _ ((ha|rfl)|rfl)
      · exact .inl (.inl (sub _ ha))
      · exact .inl (.inr rfl)
      exact .inr rfl
    · rintro _ ((ha|rfl)|rfl)
      · exact .inl ha
      · exact .inr (.inl (.inr rfl))
      exact .inr (.inr rfl)


theorem free_star (D : Fan G v) (old : cofactor n (without G v) = size (without G v))
    (new : cofactor n G = size G) : cofactor n G = cofactor n (without G v) + 5 := by
  have count : valence G v = 5 := by
    rw [← card_neighbors,← Fintype.card_coe,← Fintype.card_congr D.label.toEquiv]
    rfl
  have := Graver.partition G v
  omega

theorem IndependentExtensions.toRank (h : IndependentExtensions) : XandV := by
  constructor
  · intro n G v D e f h1 d
    obtain ⟨H,L,hfree,hold,hnew,hpair⟩ := old_basis D
    rw [← hnew,← hold]
    exact free_star L hfree (h.x L e f hfree (hpair e f h1) d)
  · intro n G v D e f e' f' a b h1 h2 ve vf ne
    obtain ⟨H,L,hfree,hold,hnew,hpair⟩ := old_basis D
    rw [← hnew,← hold]
    exact free_star L hfree
      (h.doubleV L e f e' f' a b hfree (hpair e f h1) (hpair e' f' h2) ve vf ne)

theorem IndependentExtensions.weak (h : IndependentExtensions) : WeakOrder := weak_order h.toRank

end Graver.Comparison

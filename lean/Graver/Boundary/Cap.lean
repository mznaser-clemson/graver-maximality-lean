import Graver.Boundary.Tripod
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000
open CofactorFan hiding active
variable {P : Trace T} {A : Extra u}

open Zero
theorem all_but_one (many : 5 ≤ S.card)
    (unique : ∀ e, onSet S e → ¬ (cofactor n).spans F e →
      ∀ f, onSet S f → ¬ (cofactor n).spans F f → f = e) :
    ∀ e, onSet S e → (cofactor n).spans F e := by
  intro e m
  by_contra bad
  have lift : cofactor n (join F (Spokes.erase (onSet S) e)) = cofactor n F :=
    (cofactor n).join_spanned (listing n) (by simp [listing])
      (fun f mf => Classical.byContradiction (fun no => mf.2 (unique e m bad f mf.1 no)))
  have sp := (cofactor n).spans_mono (show incl (Spokes.erase (onSet S) e)
    (join F (Spokes.erase (onSet S) e)) from fun _ a => .inr a)
    (big_edge many (fun _ h => h) m)
  have le := (cofactor n).mono (show incl (add F e)
    (add (join F (Spokes.erase (onSet S) e)) e) from fun _ a => a.imp .inl id)
  have lo := (cofactor n).mono (show incl F (add F e) from fun _ a => .inl a)
  exact bad (le_antisymm (le.trans (sp.trans lift).le) lo)

theorem fill_bound (s : Scene G A) (p : Compatible G A) :
    cofactor n (filled G u) ≤ cofactor n (without G u) + 3 := by
  obtain ⟨i,e,f,g,ef,eg,a,b,d,ne,le,lf⟩ := tripod s p
  let O := without G u
  let F := add (add (add O e) f) g
  have old : incl O F := fun _ h => .inl (.inl (.inl h))
  have endpts (h) (mh : onSet (neighbors G u) h) (bad : ¬ (cofactor n).spans F h) :
      touches h (other i e) ∧ touches h (other i f) := by
    have l : live G A h := ⟨mh,fun sp => bad ((cofactor n).spans_mono old (p.fixed h mh sp))⟩
    have out : ¬ touches h i := by
      intro t
      apply bad
      apply (cofactor n).spans_of_mem
      rcases fifth s ef eg a b d ne l t with rfl|rfl|rfl
      · exact .inl (.inl (.inr rfl))
      · exact .inl (.inr rfl)
      exact .inr rfl
    have pe : pair G A e h := Classical.byContradiction (fun no =>
      bad ((cofactor n).spans_mono (fun _ t => .inl (.inl t)) (le _ mh no)))
    have pf : pair G A f h := Classical.byContradiction (fun no =>
      bad ((cofactor n).spans_mono (fun _ t => .inl (t.imp .inl id)) (lf _ mh no)))
    exact unique_transversal a b ef.ne out (s.meet pe.swap) (s.meet pf.swap)
  have cl : ∀ h, onSet (neighbors G u) h → (cofactor n).spans F h := by
    apply all_but_one (by rw [card_neighbors,fan_degree s.fan])
    intro h mh bh j mj bj
    obtain ⟨x,y⟩ := endpts h mh bh
    obtain ⟨r,t⟩ := endpts j mj bj
    exact identify (other_diff a b ef.ne) r t x y
  have eq : cofactor n (join F (onSet (neighbors G u))) = cofactor n F :=
    (cofactor n).join_spanned (listing n) (by simp [listing]) cl
  have sub : incl (filled G u) (join F (onSet (neighbors G u))) :=
    fun i t => t.imp (old i) id
  apply ((cofactor n).mono sub).trans
  rw [eq]
  have := (cofactor n).unit O e
  have := (cofactor n).unit (add O e) f
  have := (cofactor n).unit (add (add O e) f) g
  change cofactor n (add (add (add O e) f) g) ≤ cofactor n O + 3
  omega

theorem cap (s : Scene G A) (p : Compatible G A) :
    price (insert u (neighbors G u)) G ≤ cofactor n (without G u) + 6 := by
  have hi := clique_cost (filled G u) (show u ∉ neighbors G u from off_neighbors)
    (fun _ m => .inr m)
  have sub : incl (join G (onSet (insert u (neighbors G u))))
      (join (filled G u) (onSet (insert u (neighbors G u)))) :=
    fun e m => m.elim (covered e) Or.inr
  have le := (cofactor n).mono sub
  have := fill_bound s p
  unfold price
  omega

end Graver.Boundary

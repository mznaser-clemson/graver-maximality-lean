import Graver.CofactorFan.Support

/-! Five-neighbor restriction for the generic cofactor matrix with
arbitrary polynomial constraints independent of the apex. -/
noncomputable section
namespace Graver.CofactorFan
open Spokes Complete Finset Comparison Zero
open scoped Classical
set_option maxHeartbeats 700000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n}

theorem pair_hit (D : Fan G v) {e : Spokes.Pair} {a : Vertex} (hit : e.hits a) :
    touches (D.pair e) (D.atLabel a) :=
  hit.imp (congrArg D.atLabel) (congrArg D.atLabel)

def fromVees (A : Extra v) (D : Fan G v)
    (low : A.rank G ≤ A.rank (without G v) + 4)
    {e f e' f' : Spokes.Pair} {a b : Vertex}
    (t : A.two (without G v) (D.pair e) (D.pair f))
    (t' : A.two (without G v) (D.pair e') (D.pair f'))
    (va : Vee e f a) (vb : Vee e' f' b) (ne : a ≠ b) : Scene G A := by
  have p : pair G A (D.pair e) (D.pair f) := ⟨D.pair_on _,D.pair_on _,t⟩
  have q : pair G A (D.pair e') (D.pair f') := ⟨D.pair_on _,D.pair_on _,t'⟩
  refine ⟨D,low,⟨_,_,p⟩,?_⟩
  intro i
  by_contra bad
  have hit (g) (m : live G A g) : touches g i := by
    by_contra no
    exact bad ⟨g,m,no⟩
  have ai : D.atLabel a = i := by
    by_contra hn
    exact p.ne (identify hn (pair_hit D va.1) (hit _ p.left)
      (pair_hit D va.2) (hit _ p.right))
  have bi : D.atLabel b = i := by
    by_contra hn
    exact q.ne (identify hn (pair_hit D vb.1) (hit _ q.left)
      (pair_hit D vb.2) (hit _ q.right))
  exact D.injective.ne ne (ai.trans bi.symm)

theorem star (A : Extra v) (D : Fan G v)
    (low : A.rank G ≤ A.rank (without G v) + 4)
    {e f e' f' : Spokes.Pair} {a b : Vertex}
    (t : A.two (without G v) (D.pair e) (D.pair f))
    (t' : A.two (without G v) (D.pair e') (D.pair f'))
    (va : Vee e f a) (vb : Vee e' f' b) (ne : a ≠ b) :
    ∃ z ∈ neighbors G v, ∀ g, onSet (neighbors G v) g →
      (A.spans (without G v) g ↔ touches g z) := by
  let S := fromVees A D low t t' va vb ne
  obtain ⟨z,hz,act⟩ := S.center
  refine ⟨z,hz,?_⟩
  intro g hg
  constructor
  · intro sp
    by_contra no
    have a := (act _ hg.1).mpr (fun h => no (.inl h))
    have b := (act _ hg.2).mpr (fun h => no (.inr h))
    exact (S.full a b (.inl rfl) (.inr rfl) g.property.ne).2 sp
  intro h
  by_contra no
  exact (act z hz).mp ⟨g,⟨hg,no⟩,h⟩ rfl

theorem adjacent_independent (A : Extra v) (D : Fan G v)
    (low : A.rank G ≤ A.rank (without G v) + 4)
    {e f e' f' : Spokes.Pair} {a b : Vertex}
    (t : A.two (without G v) (D.pair e) (D.pair f))
    (t' : A.two (without G v) (D.pair e') (D.pair f'))
    (va : Vee e f a) (vb : Vee e' f' b) (ne : a ≠ b)
    {g h : Graver.Edge n} {i : Fin n} (gm : onSet (neighbors G v) g)
    (hm : onSet (neighbors G v) h) (gn : ¬ A.spans (without G v) g)
    (hn : ¬ A.spans (without G v) h) (gi : touches g i) (hi : touches h i)
    (diff : g ≠ h) : A.two (without G v) g h := by
  let S := fromVees A D low t t' va vb ne
  exact (S.adjacent ⟨gm,gn⟩ gi hi diff ⟨h,⟨hm,hn⟩,other_hit hi⟩).2.2

end Graver.CofactorFan

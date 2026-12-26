import Graver.Complete

/-! Graver's two closure axioms in dimension three, in the form
(R1), (R2) of Clinch-Jackson-Tanigawa, arXiv:1911.00205. -/
noncomputable section
namespace Graver.Abstract
open Spokes Complete Finset
open scoped Classical
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}

def vertices (F : Family (Graver.Edge n)) : Finset (Fin n) :=
  univ.filter fun v => ∃ e, F e ∧ touches e v

theorem mem_vertices : v ∈ vertices F ↔ ∃ e, F e ∧ touches e v := by
  simp [vertices]

theorem vertices_join (F G : Family (Graver.Edge n)) :
    vertices (join F G) = vertices F ∪ vertices G := by
  ext v
  simp only [mem_union,mem_vertices,join,or_and_right,exists_or]

theorem endpoints : incl F (onSet (vertices F)) :=
  fun e m => ⟨mem_vertices.mpr ⟨e,m,.inl rfl⟩,mem_vertices.mpr ⟨e,m,.inr rfl⟩⟩

theorem vertices_mono (inc : incl F G) : vertices F ⊆ vertices G := by
  intro i hi
  obtain ⟨e,m,t⟩ := mem_vertices.mp hi
  exact mem_vertices.mpr ⟨e,inc _ m,t⟩

structure Axioms (r : Spokes.Rank (Graver.Edge n)) : Prop where
  a1 : ∀ F G, (vertices F ∩ vertices G).card ≤ 2 →
    incl (r.spans (join F G)) (join (onSet (vertices F)) (onSet (vertices G)))
  a2 : ∀ F G, r.spans F = onSet (vertices F) → r.spans G = onSet (vertices G) →
    3 ≤ (vertices F ∩ vertices G).card →
      r.spans (join F G) = onSet (vertices (join F G))

end Graver.Abstract

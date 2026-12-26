import Graver.Distribution.Prune
noncomputable section
namespace Graver.Distribution
open Spokes Complete Finset
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {v u : Fin n}

def core (B : Family (Edge n)) := meet B (retained touches (fun i => valence B i = 5))

theorem counts (U : Finset (Fin n))
    (lo : ∀ i ∈ U, valence B i = 5) (sub : U ⊆ neighbors B u) :
    U.card + valence (core B) u ≤ valence B u := by
  have dis : Disjoint U (neighbors (core B) u) := by
    apply Finset.disjoint_left.mpr
    intro i hi edge
    obtain ⟨_,f,hf,_,t⟩ := (One.graph_adj _ _ _).mp edge
    exact hf.2 i (lo i hi) t
  rw [← card_neighbors,← card_neighbors,← card_union_of_disjoint dis]
  exact card_le_card (union_subset sub (restrict_neighbors (fun _ h => h.1) _))

theorem core_support (w : Witness B) {e : Edge n} (sp : (spatial n).spans B e)
    (atV : touches e v) (high : ∀ i, touches e i → 7 ≤ valence B i) :
    ∃ i ∈ neighbors B v, 6 ≤ valence B i ∧
      (valence B i = 6 → 4 ≤ valence (core B) i) := by
  have retained' : retained touches (fun i => valence B i = 5) e := by
    intro i low hit
    have := high i hit
    omega
  have st : (spatial n).spans (core B) e := (w.deletion _ (fun _ a => a) e retained').mp sp
  obtain ⟨i,hi,d⟩ := support st atV
  obtain ⟨_,f,hf,_,t⟩ := (One.graph_adj _ _ _).mp hi
  have ne : valence B i ≠ 5 := fun eq => hf.2 i eq t
  have min := w.minDegree i
  refine ⟨i,restrict_neighbors (fun _ h => h.1) _ hi,by omega,fun eq => ?_⟩
  exact d.resolve_left (fun z => by have := high i z; omega)

end Graver.Distribution

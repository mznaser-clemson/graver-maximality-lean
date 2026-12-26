import Graver.Boundary.Trace
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000
open CofactorFan

variable {P : Trace T}
def support (G : Family (Graver.Edge n)) (T : Finset (Fin n)) := active G ∪ T
def Sound (P : Trace T) := ∀ F, P.test F ≤ price T F

structure Minimal (P : Trace T) (G : Family (Graver.Edge n)) : Prop extends Case P G where
  sound : Sound P
  least : ∀ {U : Finset (Fin n)} {B : Family (Graver.Edge n)} {Q : Trace U},
    Case Q B → Sound Q → (support G T).card ≤ (support B U).card
  leastCost : ∀ {U : Finset (Fin n)} {B : Family (Graver.Edge n)} {Q : Trace U},
    Case Q B → Sound Q → (support B U).card ≤ (support G T).card →
    price T G + cofactor n B ≤ price U B + cofactor n G

theorem extends_old (out : u ∉ T) :
    incl (induced G T) (induced (without G u) T) :=
  fun _ m => ⟨⟨m.1,fun h => out (inside m.2 h)⟩,m.2⟩

theorem smaller (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T)
    (inc : incl (without G u) F)
    (sub : incl F (join (without G u) (onSet (neighbors G u))))
    (free : cofactor n F = size F) (ok : P.present F) :
    price T F = cofactor n F + 3 := by
  have core : 9 ≤ size (induced F T) := c.core.trans (size_mono
    (fun e a => ⟨inc _ (extends_old out e a).1,a.2⟩))
  refine le_antisymm (three (P:=P) free core) ?_
  by_contra! bad
  have low := c.least (B:=F) (Q:=P) ⟨free,core,ok,by omega⟩ c.sound
  have s : support F T ⊆ (support G T).erase u := by
    intro i hi
    rcases mem_union.mp hi with t|t
    · obtain ⟨e,he,touch⟩ := has.mp t
      rcases sub e he with a|a
      · exact mem_erase.mpr ⟨fun eq => a.2 (eq ▸ touch),mem_union_left _ (has.mpr ⟨e,a.1,touch⟩)⟩
      have adj := inside a touch
      obtain ⟨ne,f,hf,_,ti⟩ := (One.graph_adj _ _ _).mp adj
      exact mem_erase.mpr ⟨ne.symm,mem_union_left _ (has.mpr ⟨f,hf,ti⟩)⟩
    exact mem_erase.mpr ⟨fun eq => out (eq ▸ t),mem_union_right _ t⟩
  exact (not_lt_of_ge low) ((card_le_card s).trans_lt
    (card_erase_lt_of_mem (show u ∈ support G T from mem_union_left _ m)))

theorem deletion_free (c : Case P G) (u : Fin n) :
    cofactor n (without G u) = size (without G u) := by
  have := extend_size (cofactor n) (without G u) (B:=G) (fun _ m => m.1)
  have := rank_bound (cofactor n) (without G u)
  have := c.free
  omega

theorem initial (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T) :
    price T (without G u) = cofactor n (without G u) + 3 :=
  smaller c m out (fun _ h => h) (fun _ h => .inl h) (deletion_free c.toCase u)
    (P.restrict (fun _ h => h.1) c.ok)

end Graver.Boundary

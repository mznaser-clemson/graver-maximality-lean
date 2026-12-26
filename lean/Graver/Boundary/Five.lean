import Graver.Boundary.Transfer
import Graver.Boundary.Gain
import Graver.Boundary.Lower
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000
open CofactorFan hiding active
variable {P : Trace T} {A : Extra u}

theorem away_live (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T)
    (eq : P.test = A.rank) (sub : S ⊆ neighbors G u) (four : S.card = 4) :
    ∃ e, onSet S e ∧ live G A e := by
  obtain ⟨e,mem,miss⟩ := no_clique c.free sub four
  have ne : onSet (neighbors G u) e := ⟨sub mem.1,sub mem.2⟩
  exact ⟨e,mem,ne,fun h => miss (fixed c m out eq ne h)⟩

theorem last_case (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T)
    (eq : P.test = A.rank) (d : valence G u ≤ 5) :
    valence G u = 5 ∧ price T G = cofactor n G + 2 ∧
    A.rank G = A.rank (without G u) + 4 ∧
    price T G = price T (without G u) + 4 := by
  have four := at_least_four c m out
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq (s:=neighbors G u) (n:=4)
    (by rw [card_neighbors]; exact four)
  obtain ⟨e,_,h,miss⟩ := away_live c m out eq sub card
  have lo := A.lower_four four h
  rw [A.grows.mp miss] at lo
  have test := (P.exactCost G).mp c.ok
  have ok : P.present (without G u) := P.restrict (fun _ x => x.1) c.ok
  have prior := (P.exactCost _).mp ok
  rw [eq] at test prior
  have := initial c m out
  have := deletion_gain c.free u
  have := c.upper
  omega

theorem avoiding (c : Minimal P G) (m : u ∈ active G) (out : u ∉ T)
    (eq : P.test = A.rank) (d : valence G u = 5) (i : Fin n) :
    ∃ e, live G A e ∧ ¬ touches e i := by
  have card := card_neighbors (B:=G) (v:=u)
  obtain ⟨S,sub,four⟩ := exists_subset_card_eq (s:=(neighbors G u).erase i) (n:=4)
    (by rw [card_erase_eq_ite]; split <;> omega)
  obtain ⟨e,he,miss⟩ := away_live c m out eq (sub.trans (erase_subset _ _)) four
  exact ⟨e,miss,fun t => (mem_erase.mp (sub (inside he t))).1 rfl⟩

end Graver.Boundary

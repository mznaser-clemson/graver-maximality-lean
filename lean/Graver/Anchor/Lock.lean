import Graver.Anchor.Witness
import Graver.PairBase.Finish
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Stack Twin Distribution
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {S R T : Finset (Fin n)} {a b j k l z : Fin n}
  {s : FieldAt n}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

structure Lock (B : Family (Edge n)) (a k : Fin n) where
  q : Chart B a
  hk : k ∈ neighbors B a
  l : Label B a
  pv : PivotData q ⟨k,hk⟩ l
  x : Label B a
  y : Label B a
  s : FieldAt n
  ne : x ≠ y
  hx : x.val ∈ anchors ⟨k,hk⟩ l
  hy : y.val ∈ anchors ⟨k,hk⟩ l
  nz : s ≠ 0
  site : Site (W B a) (anchors ⟨k,hk⟩ l) a k l.val s
  onto : ∀ r t, ∃ u ∈ velocities (without B a),
      pairRate k x.val u = r ∧ pairRate k y.val u = t

namespace Lock
variable (L : Lock B a k)
def tri := anchors (⟨k,L.hk⟩ : Label B a) L.l
def pts : Finset (Fin n) := {L.x.val,L.y.val}
def Holds (G : Family (Edge n)) := ∀ u ∈ velocities G, ∀ z ∈ L.pts,
  pairRate k z u = L.s * pairRate L.l.val z u

theorem sub : L.tri ⊆ neighbors B a :=
  fun _ m => (mem_erase.mp (mem_erase.mp m).2).2

theorem inside : L.pts ⊆ L.tri := by
  intro i mi
  simp only [pts,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl
  · exact L.hx
  · exact L.hy

theorem disj (ma : a ∈ S) (ap : Apart B S) : Disjoint S L.tri :=
  disjoint_left.mpr (fun _ m e => ap a ma _ m (L.sub e))

theorem lift (ma : a ∈ S) (size : 3 ≤ T.card)
    (same : velocities (pad B S T) = velocities (strip B S))
    (hz : z ∈ L.pts) (ref : L.Holds (without B a))
    (zero : Kills (Full (pad B S T) T) (gap k L.l.val z L.s)) :
    ∀ u ∈ velocities (strip B S), pairRate k z u = L.s * pairRate L.l.val z u := by
  obtain ⟨v,hv,hx,hy⟩ := L.onto 1 1
  have ok : v ∈ velocities (pad B S T) := by rw [same]; exact vel_anti (strip_sub ma) hv
  have one : pairRate k z v = 1 := by
    simp only [pts,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  obtain ⟨zl,m⟩ := mem_erase.mp (L.inside hz)
  rw [← same]
  exact unpin size (fun _ f => .inr f) (mem_erase.mp m).1.symm zl.symm zero ok one (ref v hv z hz)

end Lock
end Graver.Anchor

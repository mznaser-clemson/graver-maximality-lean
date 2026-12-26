import Graver.Bridge.GraphClassification
import Graver.Distribution.Survival
import Graver.Sharing.Exclusive
noncomputable section
namespace Graver.Distribution
open Spokes Complete Finset Bridge Sharing Twin
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {v i : Fin n}

def Selected (B : Family (Edge n)) (i : Fin n) (P : Finset (Fin n)) : Prop :=
  if valence B i = 5 ∧ HasPivot B i then
    ∃ (q : Chart B i) (k l : Label B i), PivotData q k l ∧ q.R k l = 0 ∧ P = {k.val,l.val}
  else P = ∅

theorem select (h : FirstFailure n) (w : Witness B) :
    ∃ M : Fin n → Finset (Fin n), ∀ i, Selected B i (M i) := by
  apply Classical.axiomOfChoice
  intro i
  by_cases test : valence B i = 5 ∧ HasPivot B i
  · obtain ⟨q,k,l,p,z,_⟩ := pivot_full h w test.1 test.2
    exact ⟨_,by rw [Selected,if_pos test]; exact ⟨q,k,l,p,z,rfl⟩⟩
  exact ⟨∅,by rw [Selected,if_neg test]⟩

theorem pair_info {P : Finset (Fin n)} (w : Witness B) (s : Selected B i P)
    (pv : valence B i = 5 ∧ HasPivot B i) :
    P.card = 2 ∧ P ⊆ neighbors B i ∧
    ∃ e, (spatial n).spans B e ∧ ∀ u, touches e u ↔ u ∈ P := by
  rw [Selected,if_pos pv] at s
  obtain ⟨q,k,l,data,z,rfl⟩ := s
  obtain ⟨p,_,pivot,_⟩ := data
  have ne : k.val ≠ l.val := fun eq => pivot.1.1 (Subtype.ext eq)
  refine ⟨by simp [ne],by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact k.property
    · exact l.property,?_⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · let e : Edge n := ⟨(k.val,l.val),lt⟩
    exact ⟨e,(q.closed w pv.1 (e:=e) ⟨k.property,l.property⟩).mpr z,
      fun u => by simp [e,touches,eq_comm]⟩
  have zero : q.R l k = 0 := by
    apply LinearMap.ext
    intro m
    rw [q.eval,exchange,← q.eval,z]
  let e : Edge n := ⟨(l.val,k.val),gt⟩
  exact ⟨e,(q.closed w pv.1 (e:=e) ⟨l.property,k.property⟩).mpr zero,
    fun u => by simp [e,touches,eq_comm,or_comm]⟩

def senders (f : Fin n → Finset (Fin n)) (v : Fin n) :=
  univ.filter fun i => v ∈ f i

@[simp] theorem sending {f : Fin n → Finset (Fin n)} :
    i ∈ senders f v ↔ v ∈ f i := by simp [senders]

theorem pivot_at {P : Finset (Fin n)} (s : Selected B i P) (mem : v ∈ P) :
    valence B i = 5 ∧ HasPivot B i := by
  by_contra neg
  rw [Selected,if_neg neg] at s
  simp [s] at mem

theorem flip {A : Family (Edge n)} (mem : v ∈ neighbors A i) : i ∈ neighbors A v := by
  simpa [neighbors] using ((SimpleGraph.mem_neighborFinset _ _ _).mp mem).symm

structure PivotBounds (B : Family (Edge n)) (M : Fin n → Finset (Fin n)) : Prop where
  single : ∀ i, ∀ v ∈ M i, 7 ≤ valence B v
  many : ∀ v, 2 ≤ (senders M v).card → (senders M v).card + 5 ≤ valence B v
  mixed : ∀ v, 0 < (senders M v).card → 0 < (adjacentA B v).card →
    8 ≤ valence B v ∧ (valence B v = 8 → (senders M v).card + (adjacentA B v).card ≤ 5)

theorem spare (w : Witness B) {M : Fin n → Finset (Fin n)}
    (s : ∀ i, Selected B i (M i)) (p : PivotBounds B M) (pos : 0 < (senders M v).card) :
    ∃ u ∈ neighbors B v, 6 ≤ valence B u ∧ (valence B u = 6 → 4 ≤ valence (core B) u) := by
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨_,_,e,sp,ends⟩ := pair_info w (s i) (pivot_at (s i) (sending.mp hi))
  exact core_support w sp ((ends v).mpr (sending.mp hi))
    (fun u hu => p.single i u ((ends u).mp hu))

end Graver.Distribution

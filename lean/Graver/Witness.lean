import Graver.Target

/-! Construct the Section 2 witness. The published weak order and
low-valence comparison are inputs. The basis is constructed twice by
rank augmentation, first inside the discrepancy and then globally. -/
namespace Graver
open Spokes
variable {α : Type} [Fintype α]

noncomputable def size (B : Family α) : ℕ := by
  classical
  exact (Finset.univ.filter B).card

theorem grows {B : Family α} {e : α} (h : ¬ B e) : size (add B e) = size B + 1 := by
  classical
  have hi : Finset.univ.filter (add B e) = insert e (Finset.univ.filter B) := by
    ext x
    simp [add, or_comm]
  unfold size
  rw [hi, Finset.card_insert_of_not_mem (by simp [h])]

theorem extend (r c : Spokes.Rank α) (T A : Family α) (sub : incl A T) (fuel : ℕ)
    (bound : c T ≤ c A + fuel) :
    ∃ B, incl B T ∧ c B = c T ∧ size B + c A = size A + c B ∧
      r B + c A ≤ r A + c B := by
  classical
  induction fuel generalizing A with
  | zero => exact ⟨A,sub,Nat.le_antisymm (c.mono sub) (by omega),rfl,le_rfl⟩
  | succ k ih =>
    rcases (c.mono sub).eq_or_lt with eq | lt
    · exact ⟨A,sub,eq,rfl,le_rfl⟩
    obtain ⟨e,he,h⟩ := c.augment Finset.univ.toList (fun e _ => by simp) lt
    have hn : ¬ A e := by
      intro ha
      have := c.spans_of_mem ha
      unfold Spokes.Rank.spans at this
      omega
    have hs : incl (add A e) T := by
      rintro i (hi|rfl)
      · exact sub i hi
      · exact he
    obtain ⟨B,hs',hB,hc,hr⟩ := ih _ hs (by omega)
    rw [grows hn] at hc
    have := r.unit A e
    exact ⟨B,hs',hB,by omega,by omega⟩

def allEdges (α : Type) : Family α := fun _ => True

theorem discrepancy_basis (r c : Spokes.Rank α) (E : Family α) (gap : r E < c E) :
    ∃ B, c B = size B ∧ c B = c (allEdges α) ∧ r B < c B := by
  classical
  obtain ⟨A,ha,hA,hAc,_⟩ := extend r c E nullSet
    (fun _ h => False.elim h) (c E) (by omega)
  have empty : size (nullSet : Family α) = 0 := by
    unfold size
    rw [Finset.card_eq_zero]
    ext e
    simp [nullSet]
  rw [c.zero, empty] at hAc
  obtain ⟨B,_,hBc,hB,hBr⟩ := extend r c (allEdges α) A
    (fun _ _ => trivial) (c (allEdges α)) (by omega)
  have := r.mono ha
  exact ⟨B,by omega,hBc,by omega⟩

def touches {n : ℕ} (e : Edge n) (v : Fin n) : Prop := e.val.1 = v ∨ e.val.2 = v

variable {n : ℕ}
noncomputable def listing (n : ℕ) := (Finset.univ : Finset (Edge n)).toList
noncomputable def valence (B : Family (Edge n)) := degree touches (listing n) B

structure Witness (B : Family (Edge n)) : Prop where
  free : cofactor n B = size B
  full : cofactor n B = cofactor n (allEdges (Edge n))
  stressed : spatial n B < cofactor n B
  minDegree : ∀ v, 5 ≤ valence B v
  deletion : ∀ S : Family (Fin n), (∀ v, S v → valence B v = 5) →
    ∀ e, retained touches S e → ((spatial n).spans B e ↔
      (spatial n).spans (meet B (retained touches S)) e)

theorem witness (h : FirstFailure n)
    (weak : ∀ E, spatial n E ≤ cofactor n E)
    (small : ∀ A v, valence A v ≤ 4 → spatial n A = cofactor n A) :
    ∃ B : Family (Edge n), Witness B := by
  classical
  obtain ⟨E,hE⟩ := h.1
  obtain ⟨B,hf,hb,hs⟩ := discrepancy_basis _ _ E ((weak E).lt_of_ne hE)
  refine ⟨B,hf,hb,hs,?_,?_⟩
  · intro v
    by_contra! hv
    exact hs.ne (small B v (by omega))
  · intro S low
    by_cases hn : ∃ v, S v
    · obtain ⟨v,hv⟩ := hn
      refine deleteLows _ _ B touches (listing n) (by simp [listing]) S low
        (fun A => ?_) hs small ?_
      · rw [hb]
        exact (cofactor n).mono (fun _ _ => trivial)
      · intro A hA
        apply small A v
        have no : (fun e => A e ∧ touches e v) = nullSet := by
          funext e
          exact propext ⟨fun p => (hA e p.1 v hv p.2).elim, fun h => False.elim h⟩
        unfold valence degree
        rw [no]
        simp [Spokes.count,nullSet]
    · have eq : meet B (retained touches S) = B := by
        funext e
        exact propext ⟨And.left, fun he => ⟨he, fun v hv => (hn ⟨v,hv⟩).elim⟩⟩
      rw [eq]
      exact fun _ _ => Iff.rfl
end Graver


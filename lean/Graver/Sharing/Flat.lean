import Graver.Bridge.SixOne
import Graver.Frame.Loss
import Graver.Spokes.Shared

/-! Section 7. Work with the closure after the first deletion.
Rank equality before deleting the second vertex only gives a
one-sided inequality afterwards. -/
noncomputable section
namespace Graver.Sharing
open Spokes Complete Finset Module Stack Deletion
open scoped Classical
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

variable {n : ℕ} {B A T : Family (Edge n)} {x c v : Fin n}

def close (x : Fin n) (A : Family (Edge n)) : Family (Edge n) :=
  fun e => oldPairs x e ∧ (spatial n).spans A e

theorem sub_close (sub : incl A (oldPairs x)) : incl A (close x A) :=
  fun _ he => ⟨sub _ he,(spatial n).spans_of_mem he⟩

theorem same (sub : incl A (oldPairs x)) : spatial n (close x A) = spatial n A := by
  have cover : incl (close x A) (join A (close x A)) := fun _ h => .inr h
  have hi := (spatial n).mono cover
  rw [(spatial n).join_spanned (listing n) (by simp [listing]) (fun _ h => h.2)] at hi
  exact le_antisymm hi ((spatial n).mono (sub_close sub))

theorem closed (sub : incl A (oldPairs x)) (e : Edge n) (he : oldPairs x e)
    (m : (spatial n).spans (close x A) e) : close x A e := by
  refine ⟨he,le_antisymm ?_ ((spatial n).self_le _ _)⟩
  have inc : incl (add A e) (add (close x A) e) :=
    fun f h => Or.imp (sub_close sub f) id h
  exact ((spatial n).mono inc).trans_eq (m.trans (same sub))

theorem in_close {e : Edge n} (he : oldPairs x e) (le : incl A T)
    (eq : spatial n A = spatial n T) (mem : T e) : close x A e := by
  have sub : incl (add A e) T := by
    rintro f (hf|rfl)
    · exact le f hf
    · exact mem
  exact ⟨he,le_antisymm (((spatial n).mono sub).trans_eq eq.symm)
    ((spatial n).self_le _ _)⟩

def L (B : Family (Edge n)) (x c v : Fin n) :=
  join (without B x) (onSet ((neighbors B c).erase v))

def plus (B : Family (Edge n)) (x c : Fin n) :=
  join (without B x) (onSet (neighbors B c))

def Hplus (B : Family (Edge n)) (x c v : Fin n) :=
  join (doubleDelete B x v) (onSet ((neighbors B c).erase v))

theorem delL : without (L B x c v) v = Hplus B x c v := by
  funext f
  apply propext
  constructor
  · rintro ⟨a|a,b⟩
    · exact .inl ⟨a,b⟩
    · exact .inr a
  rintro (⟨a,b⟩|a)
  · exact ⟨.inl a,b⟩
  exact ⟨.inr a,fun he => (mem_erase.mp (inside a he)).1 rfl⟩

theorem smaller : incl (L B x c v) (plus B x c) :=
  fun _ he => he.imp id (fun h => ⟨(mem_erase.mp h.1).2,(mem_erase.mp h.2).2⟩)

theorem old (awayx : x ∉ neighbors B c) : incl (plus B x c) (oldPairs x) := by
  rintro f (h|h)
  · exact away.mpr h.2
  · exact away.mpr fun t => awayx (inside h t)

theorem loss_flat (h : FirstFailure n) (w : Witness B)
    (low : valence B x = 5) (other : valence B c = 5)
    (vc : v ∈ neighbors B c) (outside : x ∉ neighbors B c)
    (gain : spatial n (plus B x c) = spatial n (without B x) + 1)
    (gain' : spatial n (L B x c v) = spatial n (without B x) + 1) :
    FlatAt B x (close x (L B x c v)) ((neighbors B c).erase v) v := by
  have sub : incl (L B x c v) (oldPairs x) := fun f hf => old outside f (smaller _ hf)
  have ne : v ≠ x := fun eq => outside (eq ▸ vc)
  refine ⟨fun _ h => h.1,fun _ h => sub_close sub _ (.inl h),closed sub,?_,
    mem_erase.mpr ⟨ne,mem_univ _⟩,?_,?_,?_⟩
  · have a := dimension (show incl (close x (L B x c v)) (oldPairs x) from fun _ h => h.1)
    have b := dimension (show incl (without B x) (oldPairs x) from fun _ g => away.mpr g.2)
    rw [same sub,gain'] at a
    rw [motion_plane h w low] at b
    omega
  · intro i hi
    obtain ⟨iv,ic⟩ := mem_erase.mp hi
    exact mem_erase.mpr ⟨iv,mem_erase.mpr ⟨fun eq => outside (eq ▸ ic),mem_univ _⟩⟩
  · rw [card_erase_of_mem vc,card_neighbors,other]
    decide
  · rw [insert_erase vc]
    intro e he
    exact in_close (old outside e (.inr he)) smaller (gain'.trans gain.symm) (.inr he)

end Graver.Sharing

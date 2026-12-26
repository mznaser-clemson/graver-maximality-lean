import Graver.Mover.Patch
import Graver.FlatProof.Active
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000

variable {c x : Fin n}
def barsAt (v c : Fin n) (T : Finset (Fin n)) : Family (Graver.Edge n) :=
  fun e => onSet T e ∧ (touches e v ∨ touches e c)

theorem remove (x : Fin n) : without (barsAt v c T) x = barsAt v c (T.erase x) := by
  funext e
  simp only [without,removeVertex,barsAt,onSet,touches,mem_erase,ne_eq]
  apply propext; tauto

theorem spoke (mx : x ∈ T) (mu : u ∈ T) (ne : x ≠ u) (h : u = v ∨ u = c) :
    u ∈ neighbors (barsAt v c T) x := by
  obtain ⟨e,tx,tu⟩ := Mover.edge_pair ne
  exact (One.graph_adj _ _ _).mpr ⟨ne,e,⟨Mover.endpoints (p:=fun j => j ∈ T) ne tx tu mx mu,
    by rcases h with rfl|rfl; exact .inl tu; exact .inr tu⟩,tx,tu⟩

theorem bars_count (vc : v ≠ c) (mv : v ∈ T) (mc : c ∈ T) :
    size (barsAt v c T) + 3 = 2*T.card ∧ cofactor n (barsAt v c T) = size (barsAt v c T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T ⊆ ({v,c} : Finset _)
    · have eq : T = {v,c} := Subset.antisymm h (insert_subset mv (singleton_subset_iff.mpr mc))
      subst T
      have deg : valence (barsAt v c {v,c}) c = 1 := by
        rw [← card_neighbors,card_eq_one]
        refine ⟨v,Subset.antisymm ?_ (singleton_subset_iff.mpr
          (spoke (by simp) (by simp) vc.symm (.inl rfl)))⟩
        intro i hi
        obtain ⟨ne,e,m,_,ti⟩ := (One.graph_adj _ _ _).mp hi
        exact mem_singleton.mpr ((mem_insert.mp (inside m.1 ti)).resolve_right
          (fun t => ne (mem_singleton.mp t).symm))
      have nil : without (barsAt v c {v,c}) c = nullSet := by
        rw [remove]
        funext e
        have lt := e.property.ne
        simp [barsAt,onSet,nullSet,vc]
        aesop
      have d := Graver.partition (barsAt v c {v,c}) c
      have r : cofactor n (barsAt v c {v,c}) = cofactor n (without (barsAt v c {v,c}) c) +
          valence (barsAt v c {v,c}) c := Zero.cofactor_zero _ _ (by omega)
      rw [nil,(cofactor n).zero] at r
      rw [nil,show size (nullSet : Family (Graver.Edge n)) = 0 by rw [size,card_eq_zero]; ext; simp [nullSet]] at d
      rw [card_pair vc]
      omega
    obtain ⟨x,m⟩ := sdiff_nonempty.mpr h
    obtain ⟨mx,out⟩ := mem_sdiff.mp m
    simp only [mem_insert,mem_singleton,not_or] at out
    have deg : valence (barsAt v c T) x = 2 := by
      rw [← card_neighbors,card_eq_two]
      refine ⟨v,c,vc,Subset.antisymm ?_ (insert_subset (spoke mx mv out.1 (.inl rfl))
        (singleton_subset_iff.mpr (spoke mx mc out.2 (.inr rfl))))⟩
      intro i hi
      obtain ⟨ne,e,g,tx,ti⟩ := (One.graph_adj _ _ _).mp hi
      have y := g.2
      simp only [mem_insert,mem_singleton]
      unfold touches at *
      omega
    have d := Graver.partition (barsAt v c T) x
    have r : cofactor n (barsAt v c T) = cofactor n (without (barsAt v c T) x) +
        valence (barsAt v c T) x := Zero.cofactor_zero _ _ (by omega)
    rw [remove] at r d
    have i := ih _ (erase_ssubset mx) (mem_erase.mpr ⟨Ne.symm out.1,mv⟩)
      (mem_erase.mpr ⟨Ne.symm out.2,mc⟩)
    have := card_erase_of_mem mx
    have := card_pos.mpr ⟨x,mx⟩
    omega

theorem nine (five : S.card = 5) (off : v ∉ S) (hc : c ∈ S) :
    let U := fun e => onSet (insert v S) e ∧ ¬ onSet (S.erase c) e
    size U = 9 ∧ cofactor n U = size U := by
  have eq : (fun e => onSet (insert v S) e ∧ ¬ onSet (S.erase c) e) = barsAt v c (insert v S) := by
    funext e
    have t (i) (m : i ∈ S) : i ≠ v := fun h => off (h ▸ m)
    have l := t e.val.1
    have r := t e.val.2
    simp only [barsAt,onSet,mem_insert,mem_erase,touches,ne_eq]
    apply propext; tauto
  dsimp only
  rw [eq]
  have a := bars_count (show v ≠ c from fun e => off (e.symm ▸ hc))
    (mem_insert_self _ S) (mem_insert_of_mem hc)
  rw [card_insert_of_not_mem off,five] at a
  omega

end Graver.Boundary

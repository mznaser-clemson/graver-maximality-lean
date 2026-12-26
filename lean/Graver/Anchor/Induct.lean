import Graver.Anchor.Orient
import Graver.Anchor.Step
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Stack Twin Distribution
open scoped Classical
variable {n : ℕ} {B : Family (Edge (n+1))} {S R T : Finset (Fin (n+1))} {a b j k l z : Fin (n+1)}
  {s : FieldAt n}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

theorem shared (ext : Comparison.XandV) (h : FirstFailure (n+1)) (w : Witness B)
    {M : Fin (n+1) → Finset (Fin (n+1))} (sel : ∀ i, Selected B i (M i))
    (lo : Lows B S) (ap : Apart B S) (moves : ∀ a ∈ S, k ∈ M a) (size : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ L : Lock B a k, L.Holds (strip B S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨b,mb⟩ := card_pos.mp (show 0 < S.card by omega)
    have card := card_erase_of_mem mb
    obtain ⟨j,mj⟩ := card_pos.mp (show 0 < (S.erase b).card by omega)
    obtain ⟨jb,mem⟩ := mem_erase.mp mj
    obtain ⟨q,hk,l,pv⟩ := orient (sel b) (moves b mb)
    obtain ⟨x,y,r,ne,hx,hy,nz,site,pair,onto⟩ :=
      PairBase.base ext h w (lo b mb) (lo j mem) jb.symm (ap b mb j mem)
        pv (pivot_at (sel j) (moves j mem)).2
    let J : Lock B b k := ⟨q,hk,l,pv,x,y,r,ne,hx,hy,nz,site,onto⟩
    have rel : J.Holds (doubleDelete B b j) := pair
    by_cases more : 2 ≤ (S.erase b).card
    · have sub : S.erase b ⊆ S := erase_subset b S
      obtain ⟨a,ma,L,pass⟩ := ih _ (erase_ssubset mb) (fun i mi => lo _ (sub mi))
        (fun i mi t mt => ap _ (sub mi) _ (sub mt)) (fun i mi => moves i (sub mi)) more
      by_cases ok : L.Holds (strip B S)
      · exact ⟨a,sub ma,L,ok⟩
      exact ⟨b,mb,J,step h w lo ap mb ma L pass ok J mj rel⟩
    refine ⟨b,mb,J,?_⟩
    have eq : ({b,j} : Finset _) = S := by
      apply eq_of_subset_of_card_le
      · intro i mi
        simp only [mem_insert,mem_singleton] at mi
        rcases mi with rfl|rfl <;> assumption
      rw [card_pair jb.symm]
      omega
    rw [← eq,strip_two]
    exact rel

end Graver.Anchor

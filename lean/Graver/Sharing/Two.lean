import Graver.Sharing.Quadratic
noncomputable section
namespace Graver.Sharing
open Spokes Complete Finset Module Stack Bridge Generic Spatial
open scoped Classical
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
variable {n : ℕ} {B : Family (Edge n)} {x c v : Fin n}

/-- The second deleted vertex is a fifth zero of an old quadratic. -/
theorem affine_loss (h : FirstFailure n) (w : Witness B)
    (low : valence B c = 5) (a : ¬ HasPivot B c) (vc : v ∈ neighbors B c) :
    2 ≤ loss B x c v := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
    by_contra! small
    obtain ⟨u,hu,⟨e,he,one⟩,old⟩ := old_rates low vc h w (show loss B x c v ≤ 1 by omega)
    have rest : u ∈ velocities (without B c) :=
      Submodule.dualAnnihilator_anti (rows_mono _ (show incl (without B c) B from fun _ g => g.1)) hu
    obtain ⟨T,rep⟩ := all_affine h w low a u rest
    have val (i j : Fin (n+1)) (hi : i ∈ neighbors B c) (hj : j ∈ neighbors B c) :
        evalPair (dualize T) (P i) (P j) = -pairRate i j u := by
      change P i (T (P j)) + P j (T (P i)) = _
      have ei : T (P i) = augment i u := rep ⟨i,hi⟩
      have ej : T (P j) = augment j u := rep ⟨j,hj⟩
      rw [ei,ej,P_apply,P_apply]
      exact mixed i j u
    let S := (neighbors B c).erase v
    have card : S.card = 4 := by unfold S; rw [card_erase_of_mem vc,card_neighbors,low]
    obtain ⟨b,d,lists,hb,_⟩ := align S S card card
    obtain ⟨A,hA⟩ := anchorBasis lists
    have sub := erase_subset v (neighbors B c)
    have prev (i j : J) : evalPair (dualize T) (P (b i)) (P (b j)) ∈
        Set.range (Isolated.renameField v) := by
      rw [val _ _ (sub (hb i)) (sub (hb j))]
      exact old _ (hb i) _ (hb j)
    have zero : evalPair (dualize T) (P v) (P v) = 0 := by
      rw [val v v vc vc]; simp [pairRate]
    have bad := quadratic v b (fun i => (mem_erase.mp (hb i)).1) A hA T prev zero
      (P e.val.1) (P e.val.2)
    rw [val _ _ (sub he.1) (sub he.2),pair_value,one] at bad
    exact one_ne_zero (neg_eq_zero.mp bad)

/-- Section 7, two type A neighbours. -/
theorem two_affine (law : Deletion.Cone.CofactorFlatLaw n)
    (h : FirstFailure n) (w : Witness B)
    (low : valence B x = 5) (a : ¬ HasPivot B x)
    (other : valence B c = 5) (b : ¬ HasPivot B c)
    (vx : v ∈ neighbors B x) (vc : v ∈ neighbors B c)
    (gain : spatial n (plus B x c) = spatial n (without B x) + 1) :
    8 ≤ valence B v := by
  have four := (gain_four (v:=v) h w other vc gain).1
  exact ((loss_inequality law h w low a other vx vc gain four).2 (affine_loss h w other b vc)).1

end Graver.Sharing

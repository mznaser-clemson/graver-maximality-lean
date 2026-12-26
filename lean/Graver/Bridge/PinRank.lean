import Graver.Bridge.Pins

noncomputable section
namespace Graver.Placement
open Spokes One Zero Module Submodule Finset Complete
open scoped Classical

variable {n : ℕ} {K : Type} [Field K] {U X : Finset (Fin n)}
  {A : Family (Edge n)} {p : Slot n → K}

theorem pinned_clique (p : Slot n → K) (U X : Finset (Fin n)) :
    dist p (onSet X) ≤ pins K U X := by
  apply span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  have eq : (∑ s : Slot n, testRow false p e s • (Pi.single s 1 : Slot n → K)) = testRow false p e := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← eq]
  apply Submodule.sum_mem
  intro s _
  by_cases hs : s.1 ∈ X
  · exact Submodule.smul_mem _ _ (single_pin (.inr hs) _)
  have h1 : s.1 ≠ e.val.1 := fun a => hs (a.symm ▸ he.1)
  have h2 : s.1 ≠ e.val.2 := fun a => hs (a.symm ▸ he.2)
  simp [testRow,direct,h1,h2]

theorem pinned_dim [Algebra ℚ K] (gen : AlgebraicIndependent ℚ p) (sub : X ⊆ U)
    (big : 3 ≤ X.card) (clique : incl (onSet X) A) (edges : incl A (onSet U)) :
    finrank K ↥(pins K U X ⊔ dist p A) +
      finrank (FieldAt n) (Motions A (onSet U)) = n * 3 := by
  let D := dist p A
  let P := pins K U X
  let T := dist p (onSet U)
  have s : D ≤ T := rows_mono _ edges
  have w : dist p (onSet X) ≤ P ⊓ D :=
    le_inf (pinned_clique _ _ _) (rows_mono _ clique)
  have le : D ≤ (P ⊔ D) ⊓ T := le_inf le_sup_right s
  have eq : (P ⊔ D) ⊔ T = ⊤ := by
    rw [sup_assoc,sup_eq_right.mpr s]
    exact pin_full gen sub big
  have ua := Submodule.finrank_sup_add_finrank_inf_eq P D
  have ub := Submodule.finrank_sup_add_finrank_inf_eq (P ⊔ D) T
  rw [eq,finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at ub
  have ac := Submodule.finrank_mono w
  have bc := Submodule.finrank_mono le
  have ar : finrank K D = spatial n A := spatial_rank gen A
  have cr (Y : Finset (Fin n)) (b : 3 ≤ Y.card) : finrank K (dist p (onSet Y)) = 3 * Y.card - 6 := by
    change rowRank K (testRow false p) (onSet Y) = _
    rw [spatial_rank gen,Complete.formula (spatial_rules n),if_neg (by omega),add_zero]
  have leu := card_le_card sub
  have cap : U.card ≤ n := by simpa using card_le_univ U
  have tr : finrank K T = 3 * U.card - 6 := cr _ (by omega)
  have xr := cr X big
  have bound : finrank K P ≤ 3 * (n - (U.card - X.card)) := pin_upper _ sub
  have a := dimension edges
  rw [Complete.formula (spatial_rules n),if_neg (by omega)] at a
  change finrank K ↥(P ⊔ D) + _ = _
  omega
end Graver.Placement

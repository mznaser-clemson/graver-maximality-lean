import Graver.Abstract.Clique
noncomputable section
namespace Graver.Abstract
open Spokes Complete Finset Comparison
open scoped Classical
variable {n : ℕ} {r : Spokes.Rank (Graver.Edge n)}
    {S T : Finset (Fin n)} {v : Fin n}
set_option maxHeartbeats 750000

open Deletion Deletion.Cone Divisor
variable {B D : Finset (Finset (Fin n))}

theorem null_same (h : Axioms r) (S : Finset (Fin n)) :
    nullity r (onSet S) = nullity (cofactor n) (onSet S) := by
  unfold nullity
  rw [clique h]

theorem null_zero (h : Axioms r) {b : Finset (Fin n)} (sm : b.card ≤ 4) :
    nullity r (onSet b) = 0 := by
  rw [null_same h,null_small (cofactor_rules n) sm]

theorem ordered (rules : Axioms r)
    (order : BodyGraph.OrderedCover B) (C : Finset (Fin n) → Family (Graver.Edge n))
    (parts : ∀ b ∈ B, incl (C b) (onSet b)) (sub : D ⊆ B) :
    ∑ b ∈ D, nullity r (C b) ≤ nullity r (pieces C D) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨b,hb,sm⟩ := order.last sub h
    have rec := ih _ (erase_ssubset hb) ((erase_subset _ _).trans sub)
    have hsub : incl (meet (C b) (pieces C (D.erase b))) (onSet (b ∩ (D.erase b).biUnion id)) := by
      rintro e ⟨h,⟨c,hc,k⟩⟩
      have u := parts b (sub hb) e h
      have w := parts c (sub (mem_erase.mp hc).2) e k
      exact ⟨mem_inter.mpr ⟨u.1,mem_biUnion.mpr ⟨c,hc,w.1⟩⟩,
        mem_inter.mpr ⟨u.2,mem_biUnion.mpr ⟨c,hc,w.2⟩⟩⟩
    have hh := null_mono r hsub
    rw [null_zero rules sm] at hh
    have j := null_join r (C b) (pieces C (D.erase b))
    have jj : incl (join (C b) (pieces C (D.erase b))) (pieces C D) := by
      rintro e (u|⟨c,hc,k⟩)
      · exact ⟨b,hb,u⟩
      exact ⟨c,(mem_erase.mp hc).2,k⟩
    have := null_mono r jj
    rw [← add_sum_erase _ _ hb]
    omega



theorem upper (law : FlatFormula n) (h : Axioms r) (G : Family (Graver.Edge n)) :
    r G ≤ cofactor n G := by
  let F := cl G
  obtain ⟨order,he⟩ := exact_defect law (cl_closed G) (cofactor_rules n)
  have lower := ordered h order onSet (fun _ _ _ h => h) Subset.rfl
  have sub : incl (pieces onSet (bodies F univ)) F := by
    rintro e ⟨b,hb,m⟩
    exact (Cone.mem.mp hb).2.2.1 e m
  have le := lower.trans (null_mono _ sub)
  simp_rw [null_same h] at le
  have a := null_sum r F
  have b := null_sum (cofactor n) F
  have m := r.mono (incl_cl G)
  rw [← cl_eq G]
  unfold F at *
  omega

end Graver.Abstract

import Graver.FlatProof.Active

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

theorem grow_clique (av : v ∉ active F) (off : v ∉ b) :
    cofactor n (join F (onSet b)) + min b.card 3 ≤
      cofactor n (join F (onSet (insert v b))) := by
  let D := join F (onSet (insert v b))
  have del : without D v = join F (onSet b) := by
    funext e
    apply propext
    constructor
    · rintro ⟨m|m,t⟩
      · exact .inl m
      exact .inr ⟨(mem_insert.mp m.1).resolve_left (fun h => t (.inl h)),
        (mem_insert.mp m.2).resolve_left (fun h => t (.inr h))⟩
    rintro (m|m)
    · exact ⟨.inl m,fun t => av (has.mpr ⟨e,m,t⟩)⟩
    exact ⟨.inr (on_mono (subset_insert _ _) _ m),fun t => off (inside m t)⟩
  have near : b ⊆ neighbors D v := by
    have h := neighbor_mono (show incl (onSet (insert v b)) D from fun _ m => .inr m) v
    rwa [on_neighbors _ (mem_insert_self _ _),erase_insert off] at h
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (s:=b) (min_le_left b.card 3)
  have deg : valence (keep D v T) v = min b.card 3 := by
    rw [← card_neighbors,keep_neighbors (sub.trans near),ct]
  have eq : cofactor n (keep D v T) = cofactor n (without D v) + min b.card 3 := by
    rw [← keep_old D v T]
    exact ((cofactor_rules n).zeroExtension _ _ (deg.le.trans (min_le_right _ _))).trans
      (congrArg (_ + ·) deg)
  rw [← del,← eq]
  exact (cofactor n).mono (fun _ m => m.1)

theorem separated_clique (few : (active F ∩ b).card ≤ 1) :
    cofactor n F + cofactor n (onSet b) ≤ cofactor n (join F (onSet b)) := by
  induction b using Finset.strongInductionOn with
  | _ b ih =>
    by_cases sub : b ⊆ active F
    · rw [inter_eq_right.mpr sub] at few
      have zero : cofactor n (onSet b) = 0 := by
        rw [Complete.formula (cofactor_rules n),if_neg (by omega)]
        omega
      rw [zero,add_zero]
      exact (cofactor n).mono (fun _ m => .inl m)
    obtain ⟨v,hv,av⟩ := not_subset.mp sub
    have rec := ih _ (erase_ssubset hv) ((card_le_card
      (inter_subset_inter (Subset.refl _) (erase_subset v b))).trans few)
    have off : v ∉ b.erase v := by simp
    have eq := Complete.add_vertex (cofactor_rules n) off
    have d := grow_clique av off
    rw [insert_erase hv] at eq d
    omega

theorem separated (few : (active F ∩ active G).card ≤ 1) :
    cofactor n F + cofactor n G ≤ cofactor n (join F G) := by
  let C := onSet (active G)
  have full := separated_clique few
  have insideG : incl G C := endpoints
  have sub : incl (join F C) (join (join F G) C) := fun _ m => m.imp .inl id
  have meetG : incl G (meet (join F G) C) := fun _ m => ⟨.inr m,insideG _ m⟩
  have h := (cofactor n).submod (join F G) C
  have le := (cofactor n).mono sub
  have m := (cofactor n).mono meetG
  unfold C at *
  omega

end Graver.FlatProof

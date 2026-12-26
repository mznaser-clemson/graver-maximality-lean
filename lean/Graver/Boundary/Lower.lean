import Graver.CofactorFan.CfStar
noncomputable section
namespace Graver.CofactorFan.Extra
open Spokes Complete Finset Comparison Midpoint Zero One Submodule
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j : Fin n} {e f : Graver.Edge n}
variable (A : Extra v)


theorem lower_four (five : 4 ≤ valence G v) (he : onSet (neighbors G v) e) :
    A.rank (add (without G v) e) + 3 ≤ A.rank G := by
  let a := e.val.1
  let b := e.val.2
  have ab : a ≠ b := e.property.ne
  have ma : a ∈ neighbors G v := he.1
  have mb : b ∈ (neighbors G v).erase a := mem_erase.mpr ⟨ab.symm,he.2⟩
  obtain ⟨T,sub,num⟩ := exists_subset_card_eq (s:=((neighbors G v).erase a).erase b)
    (n:=2) (by rw [card_erase_of_mem mb,card_erase_of_mem ma,card_neighbors]; omega)
  obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp num
  have cm := sub (show c ∈ ({c,d} : Finset _) by simp)
  have dm := sub (show d ∈ ({c,d} : Finset _) by simp)
  simp only [mem_erase] at cm dm
  let u := fun t => Zero.direction true (Midpoint.direction a b t)
  have li : LinearIndependent (FieldAt n) ![u a,u c,u d] :=
    Midpoint.cofactor_independent a b c d ab cm.2.1.symm dm.2.1.symm cm.1.symm dm.1.symm cd
  have lift (t) (ht : t ∈ neighbors G v) :
      ∃ y ∈ Crossing.placed G v (center a b), project v y = u t :=
    Crossing.axis (center a b) t ((graph_adj _ _ _).mp ht) ⟨1,by rw [one_smul]; rfl⟩

  refine A.price (q:=center a b) (le_trans le_sup_right (A.contains_old he)) ?_ _ li ?_
  · rintro g (h|rfl)
    · exact h.2
    exact fun t => off_neighbors (inside he t)
  intro t
  fin_cases t
  · exact lift a ma
  · exact lift c cm.2.2
  · exact lift d dm.2.2


end Graver.CofactorFan.Extra

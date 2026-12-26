import Graver.FlatProof.Order

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

theorem clique_cost (G : Family (Graver.Edge n)) (off : v ∉ b)
    (clq : incl (onSet b) G) :
    cofactor n (join G (onSet (insert v b))) ≤ cofactor n G + 3 := by
  let R := onSet (insert v b)
  have overlap : incl (onSet b) (meet G R) := fun f m =>
    ⟨clq _ m,on_mono (subset_insert _ _) _ m⟩
  have le := (cofactor n).mono overlap
  have bound := (cofactor n).submod G R
  have eq : cofactor n R = cofactor n (onSet b) + min b.card 3 :=
    Complete.add_vertex (cofactor_rules n) off
  unfold R at *
  omega

theorem rank_simplicial (s : Simplicial F v) :
    cofactor n F = cofactor n (without F v) + 3 := by
  have old := away_clique s.2 off_neighbors
  have sub : incl F (join (without F v) (onSet (insert v (neighbors F v)))) := by
    intro e he
    rcases (covered (v:=v) _ he) with (h|h)|h
    · exact .inl h
    · exact .inl (old _ h)
    exact .inr h
  have big := s.1
  obtain ⟨T,hs,card⟩ := exists_subset_card_eq (s:=neighbors F v) (n:=3)
    (by rw [card_neighbors];omega)
  have deg : valence (keep F v T) v = 3 := by rw [← card_neighbors,keep_neighbors hs,card]
  have eq : cofactor n (keep F v T) = cofactor n (without F v) + 3 := by
    rw [← keep_old F v T]
    exact ((cofactor_rules n).zeroExtension _ _ deg.le).trans (congrArg (_ + ·) deg)
  apply le_antisymm (((cofactor n).mono sub).trans (clique_cost _ off_neighbors old))
  rw [← eq]
  exact (cofactor n).mono (fun _ m => m.1)

def defect (b : Finset (Fin n)) := nullity (cofactor n) (onSet b)

theorem sum_defect (flat : Closed F) (s : Simplicial F v) :
    (∑ b ∈ bodies F univ, defect b) + 3 =
    (∑ b ∈ bodies (without F v) univ, defect b) + valence F v := by
  let a := insert v (neighbors F v)
  have h : ∑ b ∈ bodies F univ, defect (b.erase v) =
      ∑ b ∈ bodies (without F v) univ, defect b := by
    rw [← sum_image (inj_bodies s),image_bodies s]
    by_cases m : neighbors F v ∈ bodies (without F v) univ
    · rw [insert_eq_of_mem m]
    rw [sum_insert m,show defect (neighbors F v) = 0 from
      null_small (cofactor_rules n) (if_missing flat s m),zero_add]
  rw [← h]
  have ha : a ∈ bodies F univ := single_box s
  have init : defect a + 3 = defect (a.erase v) + valence F v := by
    have d := drop_clique (Cone.mem.mp ha).1 v
    have va : v ∈ a := mem_insert_self _ _
    have count : a.card = valence F v + 1 := by
      unfold a
      rw [card_insert_of_not_mem off_neighbors,card_neighbors]
    rw [remove_on,if_pos va,if_pos va,count] at d
    unfold defect
    omega
  have rest : (∑ b ∈ (bodies F univ).erase a, defect b) =
      ∑ b ∈ (bodies F univ).erase a, defect (b.erase v) := by
    apply sum_congr rfl
    intro b hb
    obtain ⟨neq,mem⟩ := mem_erase.mp hb
    have absent : v ∉ b := fun vb => neq (unique_box s mem vb)
    rw [erase_eq_of_not_mem absent]
  rw [← add_sum_erase _ _ ha,← add_sum_erase _ (fun b => defect (b.erase v)) ha,rest]
  omega

theorem empty_defect (empty : ¬ ∃ e, F e) : Defect F := by
  have no : bodies F univ = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro b hb
    have m := Cone.mem.mp hb
    have inc : incl (onSet b) (onSet ∅) :=
      fun e h => (empty ⟨e,m.2.2.1 _ h⟩).elim
    have big := m.1
    have small := card_le_card (clique_support (by omega) inc)
    rw [card_empty] at small
    omega
  unfold Defect
  rw [no]
  refine ⟨⟨fun _ => 0,by simp,by simp⟩,?_⟩
  have sz : size F = 0 := by
    have eq : univ.filter F = ∅ := eq_empty_of_forall_not_mem
      (fun e h => empty ⟨e,(mem_filter.mp h).2⟩)
    rw [size,eq,card_empty]
  rw [nullity,sz,Nat.zero_sub,sum_empty]

theorem CoreLaw.defect (law : CoreLaw n) (flat : Closed F) : Defect F := by
  suffices aux : ∀ d, ∀ G : Family (Graver.Edge n), size G = d → Closed G → Defect G from
    aux _ F rfl flat
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G hg closed
    by_cases nonempty : ∃ e, G e
    · by_cases cyc : Cyclic G
      · obtain ⟨i,good⟩ := law G closed nonempty cyc
        have big := good.1
        have cnt := Graver.partition G i
        obtain ⟨order,eq⟩ := ih (size (without G i)) (by omega) _ rfl (closed_del closed i)
        refine ⟨lift_order closed good order,?_⟩
        have rank := rank_simplicial good
        have total := sum_defect closed good
        unfold Graver.FlatProof.defect at total
        have first := null_sum (cofactor n) G
        have second := null_sum (cofactor n) (without G i)
        omega
      unfold Cyclic at cyc
      push_neg at cyc
      obtain ⟨e,he,miss⟩ := cyc
      obtain ⟨f,ct,step⟩ := coloop closed he miss
      exact step (ih (size (Spokes.erase G e)) (by omega) _ rfl f)
    exact empty_defect nonempty

theorem CoreLaw.formula (law : CoreLaw n) : FlatFormula n :=
  formula_of_defect fun _ h => law.defect h

end Graver.FlatProof

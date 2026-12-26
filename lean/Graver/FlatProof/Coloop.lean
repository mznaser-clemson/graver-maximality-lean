import Graver.FlatProof.Base

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

theorem span_three (sub : U ⊆ b) (num : U.card = 3) (off : v ∉ b)
    (h : incl (attach b v U) F) (he : onSet (insert v b) e) : (cofactor n).spans F e := by
  apply (cofactor n).spans_mono h
  have inc : incl (add (attach b v U) e) (onSet (insert v b)) := by
    rintro f ((m|m)|rfl)
    · exact on_mono (subset_insert _ _) f m
    · exact on_mono (insert_subset_insert _ sub) f m
    exact he
  apply le_antisymm (((cofactor n).mono inc).trans ?_) ((cofactor n).self_le _ _)
  rw [Complete.add_vertex (cofactor_rules n) off,
    Complete.star_rank (cofactor_rules n) off sub (by omega),num]
  omega

theorem big_edge (big : 5 ≤ b.card) (clq : incl (onSet b) F) (he : onSet b e) :
    (cofactor n).spans (Spokes.erase F e) e := by
  let i := e.val.1
  let j := e.val.2
  have ji : j ≠ i := (ne_of_lt e.property).symm
  have mem : j ∈ b.erase i := mem_erase.mpr ⟨ji,he.2⟩
  have mi : i ∈ b := he.1
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (s:=(b.erase i).erase j) (n:=3)
    (by rw [card_erase_of_mem mem,card_erase_of_mem mi];omega)
  have le : T ⊆ b.erase i := sub.trans (erase_subset _ _)
  have stay : insert i T ⊆ b := insert_subset mi (le.trans (erase_subset _ _))
  have avoid : j ∉ insert i T := fun h =>
    (mem_erase.mp (sub ((mem_insert.mp h).resolve_left ji))).1 rfl
  apply span_three le ct (v:=i) (by simp)
  · rintro f (m|m)
    · refine ⟨clq _ (on_mono (erase_subset _ _) _ m),?_⟩
      rintro rfl
      exact (mem_erase.mp m.1).1 rfl
    refine ⟨clq _ (on_mono stay _ m),?_⟩
    rintro rfl
    exact avoid m.2
  rw [insert_erase mi]
  exact he

theorem coloop (flat : Closed F) (he : F e)
    (miss : ¬ (cofactor n).spans (Spokes.erase F e) e) :
    Closed (Spokes.erase F e) ∧ size F = size (Spokes.erase F e) + 1 ∧
    (Defect (Spokes.erase F e) → Defect F) := by
  have eq : add (Spokes.erase F e) e = F := by
    funext f
    exact propext ⟨fun m => m.elim And.left (fun h => h ▸ he),incl_erase_add _ _ _⟩
  have narrow : incl (Spokes.erase F e) F := fun _ m => m.1
  have stay : Closed (Spokes.erase F e) := by
    intro f hf
    exact ⟨flat _ ((cofactor n).spans_mono narrow hf),fun h => miss (h ▸ hf)⟩
  have ct : size F = size (Spokes.erase F e) + 1 := by
    exact (congrArg size eq.symm).trans (grows (B:=Spokes.erase F e) (e:=e) (fun h => h.2 rfl))
  refine ⟨stay,ct,?_⟩
  have clq (b : Finset (Fin n)) (big : 5 ≤ b.card) (c : incl (onSet b) F) :
      incl (onSet b) (Spokes.erase F e) := by
    intro f hf
    exact ⟨c f hf,fun h => miss (big_edge big c (h ▸ hf))⟩
  have same : bodies (Spokes.erase F e) univ = bodies F univ := by
    ext b
    rw [Cone.mem,Cone.mem]
    constructor
    · rintro ⟨big,s,c,maximal⟩
      refine ⟨big,s,fun _ h => (c _ h).1,?_⟩
      intro d sub du co
      exact maximal d sub du (clq d (big.trans (card_le_card sub)) co)
    rintro ⟨big,s,c,maximal⟩
    exact ⟨big,s,clq _ big c,fun d sub du co => maximal d sub du (fun _ h => (co _ h).1)⟩
  have lo := (cofactor n).mono narrow
  have hi := (cofactor n).unit (Spokes.erase F e) e
  unfold Spokes.Rank.spans at miss
  rw [eq] at hi miss
  have z : nullity (cofactor n) F = nullity (cofactor n) (Spokes.erase F e) := by
    unfold nullity
    omega
  unfold Defect
  rw [same,z]
  exact id

end Graver.FlatProof

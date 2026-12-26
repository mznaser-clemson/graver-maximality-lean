import Graver.Comparison.Drop
import Graver.Comparison.FromFlat

/-! # Cyclic flats and the simplicial vertex criterion -/
noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 700000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

/-- A graph-relative form of cyclicity, using the represented rank. -/
def Cyclic (F : Family (Graver.Edge n)) : Prop :=
  ∀ e, F e → (cofactor n).spans (Spokes.erase F e) e

def Simplicial (F : Family (Graver.Edge n)) (v : Fin n) : Prop :=
  4 ≤ valence F v ∧ incl (onSet (neighbors F v)) F

def CoreLaw (n : ℕ) : Prop :=
  ∀ F : Family (Graver.Edge n), Closed F → (∃ e, F e) → Cyclic F → ∃ v, Simplicial F v

def Defect (F : Family (Graver.Edge n)) : Prop :=
  BodyGraph.OrderedCover (bodies F univ) ∧
    nullity (cofactor n) F = ∑ b ∈ bodies F univ, nullity (cofactor n) (onSet b)

theorem fresh (off : ∀ e, G e → ¬ touches e v) (sp : (cofactor n).spans G e) :
    ¬ touches e v := by
  intro hv
  have del : without (add G e) v = G := by
    funext f
    exact propext ⟨fun h => h.1.resolve_right (fun t => h.2 (t ▸ hv)),
      fun h => ⟨.inl h,off _ h⟩⟩
  have d : valence (add G e) v = 1 := by
    rw [incidence]
    have eq : (univ.filter fun f => add G e f ∧ touches f v) = {e} := by
      ext f
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => h.2.1.resolve_left (fun m => off _ m h.2.2),
        by rintro rfl; exact ⟨mem_univ _,.inr rfl,hv⟩⟩
    rw [eq,card_singleton]
  have eq : cofactor n (add G e) = cofactor n (without (add G e) v) + valence (add G e) v :=
    (cofactor_rules n).zeroExtension _ _ (show valence (add G e) v ≤ 3 by omega)
  rw [del,d,sp] at eq
  omega

theorem closed_del (flat : Closed F) (v : Fin n) : Closed (without F v) :=
  fun _ sp => ⟨flat _ ((cofactor n).spans_mono (fun _ h => h.1) sp),
    fresh (fun _ m => m.2) sp⟩

theorem global_flat
    (flat : ∀ e, onSet U e → (cofactor n).spans (induced F U) e → F e) :
    Closed (induced F U) := by
  intro e sp
  have valid (v) (t : touches e v) : v ∈ U := by
    by_contra not
    exact fresh (fun _ m a => not (inside m.2 a)) sp t
  have on : onSet U e := ⟨valid _ (.inl rfl),valid _ (.inr rfl)⟩
  exact ⟨flat _ on sp,on⟩

theorem clique_support (many : 2 ≤ b.card) (sub : incl (onSet b) (onSet U)) : b ⊆ U := by
  intro i hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (b.erase i).card by rw [card_erase_of_mem hi];omega)
  obtain ⟨ne,hj'⟩ := mem_erase.mp hj
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact (sub ⟨(j,i),lt⟩ ⟨hj',hi⟩).2
  exact (sub ⟨(i,j),lt⟩ ⟨hi,hj'⟩).1

theorem induced_bodies (F : Family (Graver.Edge n)) (U : Finset (Fin n)) :
    bodies (induced F U) univ = bodies F U := by
  ext b
  rw [Cone.mem,Cone.mem]
  constructor
  · rintro ⟨big,_,clq,maximal⟩
    refine ⟨big,clique_support (by omega) (fun _ t => (clq _ t).2),fun _ t => (clq _ t).1,?_⟩
    exact fun c bc cu cc => maximal _ bc (subset_univ _) (fun e m => ⟨cc _ m,on_mono cu e m⟩)
  rintro ⟨big,sub,clq,maximal⟩
  refine ⟨big,subset_univ _,fun e m => ⟨clq _ m,on_mono sub e m⟩,?_⟩
  intro c bc _ cc
  have b := card_le_card bc
  exact maximal _ bc (clique_support (by omega) (fun _ m => (cc _ m).2)) (fun _ m => (cc _ m).1)

theorem formula_of_defect (rule : ∀ F : Family (Graver.Edge n), Closed F → Defect F) :
    FlatFormula n := by
  intro F U flat
  obtain ⟨order,eq⟩ := rule _ (global_flat flat)
  rw [induced_bodies] at order eq
  refine ⟨order,?_⟩
  have hc : (∑ b ∈ bodies F U, nullity (cofactor n) (onSet b)) +
      3 * (∑ b ∈ bodies F U, b.card) =
      (∑ b ∈ bodies F U, (Variation.edges (endpoints F) b).card) + 6 * (bodies F U).card := by
    rw [mul_sum,mul_comm 6,← smul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    have m := Cone.mem.mp hb
    have big := m.1
    have h1 := null_sum (cofactor n) (onSet b)
    rw [Complete.formula (cofactor_rules n),if_neg (by omega)] at h1
    rw [edge_card m.2.2.1]
    omega
  have hn := null_sum (cofactor n) (induced F U)
  omega

end Graver.FlatProof

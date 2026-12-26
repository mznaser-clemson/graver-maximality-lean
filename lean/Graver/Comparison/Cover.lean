import Graver.Bridge.FlatLaw

/-! # From the cofactor flat formula to rank comparison

Across a family ordered with at most four earlier labels at each
step, the sum of the individual nullities is a lower bound for the
nullity of the union. This works also for vertex-deleted pieces.
-/
noncomputable section
namespace Graver.Comparison
open Spokes Finset Complete Deletion Deletion.Cone Divisor
open scoped Classical

/-- The flat law on arbitrary label sets, including the ambient set. -/
def FlatFormula (n : ℕ) : Prop :=
  ∀ (F : Family (Graver.Edge n)) (U : Finset (Fin n)),
    (∀ e, onSet U e → (cofactor n).spans (induced F U) e → F e) →
    let T := bodies F U
    BodyGraph.OrderedCover T ∧
    cofactor n (induced F U) + (∑ b ∈ T, (Variation.edges (endpoints F) b).card) + 6 * T.card =
      size (induced F U) + 3 * (∑ b ∈ T, b.card)

variable {n : ℕ} {G F : Family (Graver.Edge n)} {v : Fin n}
  {B S : Finset (Finset (Fin n))} {b c : Finset (Fin n)}

theorem FlatFormula.smaller (law : FlatFormula n) : CofactorFlatLaw n :=
  fun F U _ h => law F U h

def nullity (r : Spokes.Rank (Graver.Edge n)) (A : Family (Graver.Edge n)) := size A - r A

theorem null_sum (r : Spokes.Rank (Graver.Edge n)) (A : Family (Graver.Edge n)) :
    nullity r A + r A = size A := Nat.sub_add_cancel (rank_bound r A)

theorem null_mono (r : Spokes.Rank (Graver.Edge n)) {A C} (h : incl A C) :
    nullity r A ≤ nullity r C := by
  have := extend_size r A h
  unfold nullity
  omega

theorem null_join (r : Spokes.Rank (Graver.Edge n)) (A C : Family (Graver.Edge n)) :
    nullity r A + nullity r C ≤ nullity r (join A C) + nullity r (meet A C) := by
  have count : size (join A C) + size (meet A C) = size A + size C := by
    unfold size
    rw [show univ.filter (join A C) = univ.filter A ∪ univ.filter C by
      ext; simp [join], show univ.filter (meet A C) = univ.filter A ∩ univ.filter C by
      ext; simp [meet]]
    exact card_union_add_card_inter _ _
  have := r.submod A C
  have a := null_sum r A
  have b := null_sum r C
  have c := null_sum r (join A C)
  have d := null_sum r (meet A C)
  omega

theorem remove_on (b : Finset (Fin n)) (v : Fin n) :
    without (onSet b) v = onSet (b.erase v) := by
  funext e
  apply propext
  simp only [without,removeVertex,onSet,touches,mem_erase]
  tauto

theorem on_neighbors (b : Finset (Fin n)) (hv : v ∈ b) :
    neighbors (onSet b) v = b.erase v := by
  ext i
  change i ∈ (graphOf (onSet b)).neighborFinset v ↔ _
  rw [One.graph_adj,mem_erase]
  constructor
  · rintro ⟨ne,e,h,_,hi⟩
    exact ⟨ne.symm,inside h hi⟩
  · rintro ⟨ne,h⟩
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨ne.symm,⟨(i,v),lt⟩,⟨h,hv⟩,.inr rfl,.inl rfl⟩
    exact ⟨ne.symm,⟨(v,i),lt⟩,⟨hv,h⟩,.inl rfl,.inr rfl⟩

theorem null_small {r : Spokes.Rank (Graver.Edge n)} (rules : LowRules r touches (listing n))
    (small : b.card ≤ 4) : nullity r (onSet b) = 0 := by
  induction b using Finset.induction_on with
  | empty =>
    have eq : size (onSet (∅ : Finset (Fin n))) = 0 := by
      unfold size
      rw [card_eq_zero]
      ext e
      simp [onSet]
    simp [nullity,eq]
  | @insert v b hv ih =>
    rw [card_insert_of_not_mem hv] at small
    have degree : valence (onSet (insert v b)) v = b.card := by
      rw [← card_neighbors,on_neighbors _ (mem_insert_self _ _),erase_insert hv]
    have sz := Graver.partition (onSet (insert v b)) v
    rw [degree,remove_on,erase_insert hv] at sz
    specialize ih (by omega)
    unfold nullity at ih ⊢
    rw [Complete.add_vertex rules hv,min_eq_left (by omega)]
    omega

def pieces (C : Finset (Fin n) → Family (Graver.Edge n)) (S : Finset (Finset (Fin n))) :
    Family (Graver.Edge n) := fun e => ∃ b ∈ S, C b e

theorem ordered_lower {r : Spokes.Rank (Graver.Edge n)} (rules : LowRules r touches (listing n))
    (order : BodyGraph.OrderedCover B) (C : Finset (Fin n) → Family (Graver.Edge n))
    (parts : ∀ b ∈ B, incl (C b) (onSet b)) (sub : S ⊆ B) :
    ∑ b ∈ S, nullity r (C b) ≤ nullity r (pieces C S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨b,hb,sm⟩ := order.last sub h
    have rec := ih _ (erase_ssubset hb) ((erase_subset _ _).trans sub)
    have hsub : incl (meet (C b) (pieces C (S.erase b))) (onSet (b ∩ (S.erase b).biUnion id)) := by
      rintro e ⟨h,⟨c,hc,k⟩⟩
      have u := parts b (sub hb) e h
      have w := parts c (sub (mem_erase.mp hc).2) e k
      exact ⟨mem_inter.mpr ⟨u.1,mem_biUnion.mpr ⟨c,hc,w.1⟩⟩,
        mem_inter.mpr ⟨u.2,mem_biUnion.mpr ⟨c,hc,w.2⟩⟩⟩
    have hh := null_mono r hsub
    rw [null_small rules sm] at hh
    have j := null_join r (C b) (pieces C (S.erase b))
    have jj : incl (join (C b) (pieces C (S.erase b))) (pieces C S) := by
      rintro e (u|⟨c,hc,k⟩)
      · exact ⟨b,hb,u⟩
      exact ⟨c,(mem_erase.mp hc).2,k⟩
    have := null_mono r jj
    rw [← add_sum_erase _ _ hb]
    omega


theorem edge_card (h : incl (onSet b) F) :
    (Variation.edges (endpoints F) b).card = size (onSet b) := by
  have eq : (Variation.edges (endpoints F) b).image Subtype.val = univ.filter (onSet b) := by
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    · intro he
      have t := (mem_filter.mp he).2
      exact mem_image.mpr ⟨⟨e,h _ t⟩,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,eq]
  rfl

def Closed (F : Family (Graver.Edge n)) : Prop := ∀ e, (cofactor n).spans F e → F e
def cl (G : Family (Graver.Edge n)) : Family (Graver.Edge n) := (cofactor n).spans G

theorem incl_cl (G : Family (Graver.Edge n)) : incl G (cl G) :=
  fun _ h => (cofactor n).spans_of_mem h

theorem cl_eq (G : Family (Graver.Edge n)) : cofactor n (cl G) = cofactor n G := by
  have h := (cofactor n).join_spanned (A:=G) (B:=cl G) (listing n)
    (by simp [listing]) (fun _ h => h)
  exact le_antisymm (((cofactor n).mono (show incl (cl G) (join G (cl G))
    from fun _ t => .inr t)).trans h.le) ((cofactor n).mono (incl_cl G))

theorem cl_closed (G : Family (Graver.Edge n)) : Closed (cl G) := by
  intro e he
  have h : incl (add G e) (add (cl G) e) :=
    fun _ t => t.imp (incl_cl G _) id
  exact le_antisymm (((cofactor n).mono h).trans (he.trans (cl_eq G)).le)
    ((cofactor n).self_le _ _)

theorem exact_defect (law : FlatFormula n) (closed : Closed F)
    {r : Spokes.Rank (Graver.Edge n)} (rules : LowRules r touches (listing n)) :
    BodyGraph.OrderedCover (bodies F univ) ∧
    nullity (cofactor n) F = ∑ b ∈ bodies F univ, nullity r (onSet b) := by
  have eq : induced F univ = F := by funext e; simp [induced,meet,onSet]
  have h := law F univ (by rw [eq]; exact fun e _ he => closed e he)
  refine ⟨h.1,?_⟩
  have hr := h.2
  rw [eq] at hr
  let T := bodies F univ
  have hc : (∑ b ∈ T, nullity r (onSet b)) + 3 * (∑ b ∈ T, b.card) =
      (∑ b ∈ T, (Variation.edges (endpoints F) b).card) + 6 * T.card := by
    rw [mul_sum,mul_comm 6,← smul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    have h := Cone.mem.mp hb
    have big := h.1
    have h1 := null_sum r (onSet b)
    rw [Complete.formula rules,if_neg (by omega)] at h1
    rw [edge_card h.2.2.1]
    omega
  have hn := null_sum (cofactor n) F
  unfold T at hc
  omega

theorem FlatFormula.compare (law : FlatFormula n) (G : Family (Graver.Edge n)) :
    spatial n G ≤ cofactor n G := by
  let F := cl G
  obtain ⟨order,he⟩ := exact_defect law (cl_closed G) (spatial_rules n)
  have lower := ordered_lower (spatial_rules n) order onSet (fun _ _ _ h => h) Subset.rfl
  have sub : incl (pieces onSet (bodies F univ)) F := by
    rintro e ⟨b,hb,h⟩
    exact (Cone.mem.mp hb).2.2.1 e h
  have le := lower.trans (null_mono _ sub)
  have a := null_sum (spatial n) F
  have b := null_sum (cofactor n) F
  have m := (spatial n).mono (incl_cl G)
  rw [← cl_eq G]
  unfold F at *
  omega

theorem weak_of_formula (law : ∀ n, FlatFormula n) : WeakOrder :=
  fun n => (law n).compare

end Graver.Comparison

import Graver.Comparison.FromFlat

/-! Lower bounds for deletion in a closed cofactor graph, in terms of
the bodies through a vertex and its neighbors outside those bodies. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Comparison Finset Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 550000
variable {n : ℕ} {F : Family (Graver.Edge n)} {v : Fin n}

def shell (F : Family (Graver.Edge n)) (v : Fin n) :=
  Variation.covered (Comparison.through F v)

def vacant (F : Family (Graver.Edge n)) (v : Fin n) :=
  neighbors F v \ shell F v

theorem shell_subset : shell F v ⊆ insert v (neighbors F v) := by
  intro i hi
  obtain ⟨b,hb,ib⟩ := covered_iff.mp hi
  exact Comparison.near hb ib

theorem covered_card (hn : (Comparison.through F v).Nonempty) :
    (shell F v).card + (vacant F v).card = valence F v + 1 := by
  obtain ⟨b,hb⟩ := hn
  have mem : v ∈ shell F v := covered_iff.mpr ⟨b,hb,(mem_filter.mp hb).2⟩
  have eq : insert v (neighbors F v) \ shell F v = vacant F v := by
    ext y
    by_cases h : y = v
    · subst y; simp [vacant,mem]
    simp [vacant,h]
  have count := card_sdiff_add_card_eq_card (shell_subset (F:=F) (v:=v))
  rw [eq,card_insert_of_not_mem off_neighbors,card_neighbors,add_comm] at count
  exact count

theorem extend_clique {b : Finset (Fin n)} (big : 5 ≤ b.card) (clq : incl (onSet b) F) :
    ∃ c ∈ bodies F univ, b ⊆ c := by
  let T := univ.filter (fun c => b ⊆ c ∧ incl (onSet c) F)
  obtain ⟨c,hc,maximal⟩ := exists_max_image T Finset.card
    ⟨b,mem_filter.mpr ⟨mem_univ _,Subset.rfl,clq⟩⟩
  obtain ⟨bc,cf⟩ := (mem_filter.mp hc).2
  refine ⟨c,Cone.mem.mpr ⟨big.trans (card_le_card bc),subset_univ _,cf,?_⟩,bc⟩
  intro d cd _ df
  exact (eq_of_subset_of_card_le cd (maximal d
    (mem_filter.mpr ⟨mem_univ _,bc.trans cd,df⟩))).symm

theorem shell_bodies (hn : (Comparison.through F v).Nonempty) :
    bodies F (shell F v) = Comparison.through F v := by
  obtain ⟨_,sub,_,apex⟩ := Cone.through (F:=F) (U:=univ) (filter_subset _ _) hn
    (i:=v) (fun _ h => (mem_filter.mp h).2)
  refine Subset.antisymm ?_ sub
  intro b hb
  have m := Cone.mem.mp hb
  obtain ⟨c,hc,bc⟩ := extend_clique m.1 m.2.2.1
  have cc : c ∈ Comparison.through F v := mem_filter.mpr ⟨hc,bc (apex _ hb)⟩
  have eq := m.2.2.2 c bc (fun _ h => covered_iff.mpr ⟨c,cc,h⟩) (Cone.mem.mp hc).2.2.1
  exact eq ▸ cc

theorem shell_strict (closed : Closed F) (two : 2 ≤ (Comparison.through F v).card) :
    cofactor n (induced F (shell F v)) + 7 ≤ 3 * (shell F v).card := by
  let U := shell F v
  let T := Comparison.through F v
  have all (b) (hb : b ∈ T) : b ⊆ U := fun _ h => covered_iff.mpr ⟨b,hb,h⟩
  obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp two
  have u : 5 ≤ U.card :=
    (Cone.mem.mp (mem_filter.mp hb).1).1.trans (card_le_card (all _ hb))
  by_contra! weak
  have ge : cofactor n (onSet U) ≤ cofactor n (induced F U) := by
    rw [Complete.formula (cofactor_rules n),if_neg (by omega)]
    change 3 * U.card < cofactor n (induced F U) + 7 at weak
    omega
  have cl : incl (onSet U) F := by
    intro e he
    apply closed e
    apply (cofactor n).spans_mono (A:=induced F U) (fun _ h => h.1)
    apply le_antisymm _ ((cofactor n).self_le _ _)
    apply le_trans _ ge
    apply (cofactor n).mono
    rintro _ (m|rfl)
    · exact m.2
    · exact he
  have eq (a) (ha : a ∈ T) : U = a :=
    (Cone.mem.mp (mem_filter.mp ha).1).2.2.2 U (all _ ha) (subset_univ _) cl
  exact ne ((eq b hb).symm.trans (eq c hc))

theorem incident (law : FlatFormula n) (closed : Closed F)
    (two : 2 ≤ (Comparison.through F v).card) :
    2 * Variation.incidentExcess (endpoints F) (Comparison.through F v) v + 4 ≤
      3 * (Comparison.through F v).card := by
  let T := Comparison.through F v
  have hn : T.Nonempty := card_pos.mp (by unfold T; omega)
  have apex (b) (hb : b ∈ T) : v ∈ b := (mem_filter.mp hb).2
  have clique (b) (hb : b ∈ T) : incl (onSet b) F :=
    (Cone.mem.mp (mem_filter.mp hb).1).2.2.1
  have repeated (a : BodyGraph.Idx F)
      (h : 1 < Variation.multiplicity (endpoints F) T a) : touches a.val v := by
    obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp h
    obtain ⟨mb,eb⟩ := mem_filter.mp hb
    obtain ⟨mc,ec⟩ := mem_filter.mp hc
    obtain ⟨u,w⟩ := (mem_filter.mp eb).2
    obtain ⟨u',w'⟩ := (mem_filter.mp ec).2
    by_contra bad
    have hi : v ≠ a.val.val.1 := fun eq => bad (.inl eq.symm)
    have hj : v ≠ a.val.val.2 := fun eq => bad (.inr eq.symm)
    have card : ({v,a.val.val.1,a.val.val.2} : Finset _).card = 3 :=
      card_eq_three.mpr ⟨_,_,_,hi,hj,a.val.property.ne,rfl⟩
    have sub : ({v,a.val.val.1,a.val.val.2} : Finset _) ⊆ b ∩ c :=
      insert_subset (mem_inter.mpr ⟨apex _ mb,apex _ mc⟩)
        (insert_subset (mem_inter.mpr ⟨u,u'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨w,w'⟩)))
    have upper := overlap_bound closed (mem_filter.mp mb).1 (mem_filter.mp mc).1 ne
    have lower := card_le_card sub
    omega
  have rank := (law F (shell F v) (fun e _ h =>
    closed e ((cofactor n).spans_mono (fun _ m => m.1) h))).2
  have count := edge_bound F (shell F v)
  have cap := shell_strict closed two
  rw [shell_bodies hn] at rank count
  apply BodyGraph.incident (F:=F) (S:=T) (T:=T) Subset.rfl hn rfl apex
    (fun _ hb => le_trans (by decide : 3 ≤ 5) (Cone.mem.mp (mem_filter.mp hb).1).1) clique repeated
  unfold shell at rank count cap
  unfold T
  omega

theorem loss_many (law : FlatFormula n) (closed : Closed F)
    (two : 2 ≤ (Comparison.through F v).card) :
    2 * cofactor n (without F v) + 3 * (Comparison.through F v).card +
      4 + 2 * (vacant F v).card ≤ 2 * cofactor n F := by
  have hn : (Comparison.through F v).Nonempty := card_pos.mp (by omega)
  have cnt := BodyGraph.through_count (F:=F) (v:=v) hn
    (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (Cone.mem.mp (mem_filter.mp h).1).2.2.1)
  have eq := covered_card hn
  unfold shell at eq
  have := incident law closed two
  have := flat_drop law closed v
  omega

theorem loss_single (law : FlatFormula n) (closed : Closed F)
    (one : (Comparison.through F v).card = 1) :
    cofactor n (without F v) + 3 + (vacant F v).card ≤ cofactor n F := by
  have hn : (Comparison.through F v).Nonempty := card_pos.mp (by omega)
  have eq := covered_card hn
  have drop := flat_drop law closed v
  obtain ⟨b,hb⟩ := card_eq_one.mp one
  have sh : shell F v = b := by
    ext i
    simp [shell,covered_iff,hb]
  rw [sh] at eq
  rw [hb,sum_singleton,card_singleton] at drop
  omega

theorem loss_none (law : FlatFormula n) (closed : Closed F)
    (zero : (Comparison.through F v).card = 0) :
    cofactor n (without F v) + valence F v ≤ cofactor n F := by
  have drop := flat_drop law closed v
  simpa [card_eq_zero.mp zero] using drop

/-- A subgraph spanning an edge which it omits forces that edge
to be covered by a body of the ambient flat. -/
theorem covered_of_spanned (law : FlatFormula n) (closed : Closed F)
    {D : Family (Graver.Edge n)} (sub : incl D F) {e : Graver.Edge n}
    (span : (cofactor n).spans D e) (out : ¬D e) :
    ∃ b ∈ bodies F univ, onSet b e := by
  by_contra! missing
  let H := fun f => F f ∧ f ≠ e
  have subH : incl H F := fun _ h => h.1
  have same : add H e = F := by
    funext f
    apply propext
    constructor
    · rintro (m|rfl)
      · exact m.1
      exact closed _ ((cofactor n).spans_mono sub span)
    intro m
    exact or_iff_not_imp_right.mpr fun ne => ⟨m,ne⟩
  have eq := (cofactor n).spans_mono (B:=H)
    (A:=D) (fun f h => ⟨sub _ h,fun eq => out (eq ▸ h)⟩) span
  unfold Spokes.Rank.spans at eq
  rw [same] at eq
  obtain ⟨order,defect⟩ := exact_defect law closed (cofactor_rules n)
  have low := ordered_lower (cofactor_rules n) order onSet (fun _ _ _ h => h) Subset.rfl
  have inc : incl (pieces onSet (bodies F univ)) H := by
    rintro f ⟨b,hb,h⟩
    exact ⟨(Cone.mem.mp hb).2.2.1 _ h,fun eq => missing b hb (eq ▸ h)⟩
  have high := low.trans (null_mono _ inc)
  have size := grows (show ¬ H e from fun h => h.2 rfl)
  rw [same] at size
  have := null_sum (cofactor n) H
  have := null_sum (cofactor n) F
  omega

theorem generated_cap {D : Family (Graver.Edge n)} (sub : incl D F)
    (rank : cofactor n F = cofactor n D) (v : Fin n) :
    cofactor n F ≤ cofactor n (without F v) + valence D v := by
  have inc : incl (without D v) (without F v) := fun _ h => ⟨sub _ h.1,h.2⟩
  have := (cofactor n).mono inc
  have := extend_size (cofactor n) (without D v) (B:=D) (fun _ h => h.1)
  have := Graver.partition D v
  omega

/-- No clique in F contains two labels of the set S. -/
def Sparse (F : Family (Graver.Edge n)) (S : Finset (Fin n)) : Prop :=
  ∀ e, onSet S e → ¬ F e

theorem shell_slots {S : Finset (Fin n)} (sparse : Sparse F S) :
    (S ∩ shell F v).card ≤ (Comparison.through F v).card := by
  let I := S ∩ shell F v
  choose b hb hx using fun i : I => covered_iff.mp (mem_inter.mp i.property).2
  have inj : Function.Injective b := by
    intro i j eq
    have hi := hx i
    have hj : j.val ∈ b i := eq.symm ▸ hx j
    have li := (mem_inter.mp i.property).1
    have lj := (mem_inter.mp j.property).1
    have cl := (Cone.mem.mp (mem_filter.mp (hb i)).1).2.2.1
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (sparse ⟨(i.val,j.val),h⟩ ⟨li,lj⟩ (cl _ ⟨hi,hj⟩)).elim
    · exact Subtype.ext h
    · exact (sparse ⟨(j.val,i.val),h⟩ ⟨lj,li⟩ (cl _ ⟨hj,hi⟩)).elim
  have le := card_le_card (show univ.image b ⊆ Comparison.through F v by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hb _)
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at le

theorem slots {S : Finset (Fin n)} (sub : S ⊆ neighbors F v)
    (sparse : Sparse F S) :
    S.card ≤ (Comparison.through F v).card + (vacant F v).card := by
  have a := shell_slots (v:=v) sparse
  have b := card_le_card (sdiff_subset_sdiff sub (Subset.refl (shell F v)))
  have := card_sdiff_add_card_inter S (shell F v)
  unfold vacant
  omega

end Graver.Recipients

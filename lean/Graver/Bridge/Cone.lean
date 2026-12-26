import Graver.Bridge.Restore
import Graver.Divisor.BodyGraph

/-! An induced flat on the union of bodies through a vertex is a
cone with that vertex as apex. Every maximal clique contains it.
The incident bound can therefore use the rank formula on this
induced flat without tracing stresses on omitted bodies. -/
noncomputable section
namespace Graver.Deletion.Cone
open Spokes Complete Finset Divisor Divisor.Variation
open scoped Classical
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

variable {n : ℕ} {U W X b c : Finset (Fin n)} {F B : Family (Edge n)}
  {v x i : Fin n} {S : Finset (Finset (Fin n))}

def Maximal (F : Family (Edge n)) (U b : Finset (Fin n)) : Prop :=
  5 ≤ b.card ∧ b ⊆ U ∧ incl (onSet b) F ∧
    ∀ c, b ⊆ c → c ⊆ U → incl (onSet c) F → c = b

def bodies (F : Family (Edge n)) (U : Finset (Fin n)) :=
  U.powerset.filter (Maximal F U)

theorem mem : b ∈ bodies F U ↔ Maximal F U b :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.2.1,h⟩⟩

def induced (F : Family (Edge n)) (U : Finset (Fin n)) := meet F (onSet U)

def Formula (F : Family (Edge n)) (U : Finset (Fin n)) : Prop :=
  let T := bodies F U
  spatial n (induced F U) + (∑ b ∈ T, (Variation.edges (endpoints F) b).card) + 6 * T.card =
    size (induced F U) + 3 * (∑ b ∈ T, b.card)

theorem on_mono (s : b ⊆ U) : incl (onSet b) (onSet U) :=
  fun _ e => ⟨s e.1,s e.2⟩

theorem full_clique (flat : FlatAt B x F X v) (sub : U ⊆ univ.erase x)
    {A : Family (Edge n)} (inside : incl A F) (onU : incl A (onSet U))
    (high : spatial n (onSet U) ≤ spatial n A) : incl (onSet U) F := by
  intro e he
  apply flat.flat e (on_mono sub _ he)
  apply (spatial n).spans_mono inside
  have inc : incl (add A e) (onSet U) := by
    rintro f (hf|rfl)
    exact onU _ hf
    exact he
  exact le_antisymm (((spatial n).mono inc).trans high) ((spatial n).self_le _ _)

theorem overlap (flat : FlatAt B x F X v) (sub : U ⊆ univ.erase x)
    (hb : Maximal F U b) (hc : Maximal F U c) (big : 3 ≤ (b ∩ c).card) :
    b = c := by

  have le (a d : Finset (Fin n)) (ma : Maximal F U a) (md : Maximal F U d)
      (h : 3 ≤ (a ∩ d).card) : d ⊆ a := by
    intro j hj
    by_contra no
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq h
    have ta : T ⊆ a := ht.trans inter_subset_left
    have td : insert j T ⊆ d := insert_subset hj (ht.trans inter_subset_right)
    have u := insert_subset (md.2.1 hj) ma.2.1
    have f : incl (attach a j T) F :=
      fun e m => m.elim (ma.2.2.1 e) (fun he => md.2.2.1 _ (on_mono td _ he))
    have inc : incl (attach a j T) (onSet (insert j a)) :=
      fun e m => m.elim (on_mono (subset_insert j a) e) (on_mono (insert_subset_insert j ta) e)
    have cl := full_clique flat (u.trans sub) f inc (by
      rw [Complete.add_vertex (spatial_rules n) no,
        Complete.star_rank (spatial_rules n) no ta (by omega),ct]
      omega)
    have eq := ma.2.2.2 _ (subset_insert _ _) u cl
    exact no (eq ▸ mem_insert_self j a)
  exact Subset.antisymm (le c b hc hb (by rwa [inter_comm])) (le b c hb hc big)


theorem covered_iff : i ∈ Variation.covered S ↔ ∃ b ∈ S, i ∈ b := by
  simp [Variation.covered,Variation.degree,card_pos,Finset.Nonempty]

theorem restrict_maximal (sub : W ⊆ U) (h : b ∈ bodies F U) (inside : b ⊆ W) :
    b ∈ bodies F W := by
  obtain ⟨big,_,cl,m⟩ := mem.mp h
  exact mem.mpr ⟨big,inside,cl,fun d t s => m d t (s.trans sub)⟩

theorem through (sub : S ⊆ bodies F U) (hn : S.Nonempty)
    (all : ∀ b ∈ S, i ∈ b) :
    Variation.covered S ⊆ U ∧ S ⊆ bodies F (Variation.covered S) ∧
    Variation.covered S = Variation.covered (bodies F (Variation.covered S)) ∧
    ∀ c ∈ bodies F (Variation.covered S), i ∈ c := by
  have cap : Variation.covered S ⊆ U := by
    intro t ht
    obtain ⟨b,hb,bt⟩ := covered_iff.mp ht
    exact (mem.mp (sub hb)).2.1 bt
  have sub' : S ⊆ bodies F (Variation.covered S) := by
    intro b hb
    exact restrict_maximal cap (sub hb) fun _ ht => covered_iff.mpr ⟨b,hb,ht⟩
  obtain ⟨b,hb⟩ := hn
  have apex : i ∈ Variation.covered S := covered_iff.mpr ⟨b,hb,all _ hb⟩
  refine ⟨cap,sub',?_,?_⟩
  · ext j
    constructor
    · intro h
      obtain ⟨c,hc,jc⟩ := covered_iff.mp h
      exact covered_iff.mpr ⟨c,sub' hc,jc⟩
    · intro h
      obtain ⟨c,hc,jc⟩ := covered_iff.mp h
      exact (mem.mp hc).2.1 jc
  · intro c hc
    obtain ⟨_,inc,cl,m⟩ := mem.mp hc
    have add : incl (onSet (insert i c)) F := by
      intro e he
      rcases mem_insert.mp he.1 with h|h <;> rcases mem_insert.mp he.2 with k|k
      · exact (e.property.ne (h.trans k.symm)).elim
      · obtain ⟨d,hd,hk⟩ := covered_iff.mp (inc k)
        exact (mem.mp (sub hd)).2.2.1 e ⟨h.symm ▸ all d hd,hk⟩
      · obtain ⟨d,hd,hh⟩ := covered_iff.mp (inc h)
        exact (mem.mp (sub hd)).2.2.1 e ⟨hh,k.symm ▸ all d hd⟩
      · exact cl e ⟨h,k⟩
    have eq := m _ (subset_insert _ _) (insert_subset apex inc) add
    exact eq ▸ mem_insert_self i c

theorem repeat_edge (flat : FlatAt B x F X v) (sub : U ⊆ univ.erase x)
    (all : ∀ b ∈ bodies F U, i ∈ b) (a : BodyGraph.Idx F)
    (two : 1 < multiplicity (endpoints F) (bodies F U) a) : touches a.val i := by
  obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp two
  obtain ⟨mb,eb⟩ := mem_filter.mp hb
  obtain ⟨mc,ec⟩ := mem_filter.mp hc
  obtain ⟨u,w⟩ := (mem_filter.mp eb).2
  obtain ⟨u',w'⟩ := (mem_filter.mp ec).2
  by_contra h
  apply ne (overlap flat sub (mem.mp mb) (mem.mp mc) ?_)
  have hi : i ≠ a.val.val.1 := fun eq => h (.inl eq.symm)
  have hj : i ≠ a.val.val.2 := fun eq => h (.inr eq.symm)
  have card : ({i,a.val.val.1,a.val.val.2} : Finset _).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,hi,hj,a.val.property.ne,rfl⟩
  rw [← card]
  exact card_le_card (insert_subset (mem_inter.mpr ⟨all _ mb,all _ mc⟩)
    (insert_subset (mem_inter.mpr ⟨u,u'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨w,w'⟩))))

end Graver.Deletion.Cone

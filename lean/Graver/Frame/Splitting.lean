import Graver.Divisor.BodyGraph

/-! Stress splitting for an ordered family of cliques.
Each clique meets its predecessors in at most four labels. Taking the
last clique in a putative dependence isolates a stress on those labels.
The full rank formula is used only after directness has been established.
-/

noncomputable section
namespace Graver.Divisor.BodyGraph
open Graver.Deletion Variation Stress
open Module Submodule Spokes Complete Finset
open scoped Classical

section Ordered
variable {I E W : Type*} [DecidableEq I] [Fintype E] [AddCommGroup W] [Module ℝ W]

/-- A numbering of bodies in which each body shares at most four
labels with the union of its predecessors. -/
def OrderedCover (B : Finset (Finset I)) : Prop :=
  ∃ t : Finset I → ℕ, Set.InjOn t B ∧ ∀ b ∈ B,
    (b ∩ (B.filter fun c => t c < t b).biUnion id).card ≤ 4

variable {B : Finset (Finset I)}

theorem OrderedCover.last (order : OrderedCover B) {S : Finset (Finset I)}
    (sub : S ⊆ B) (ne : S.Nonempty) :
    ∃ b ∈ S, (b ∩ (S.erase b).biUnion id).card ≤ 4 := by
  obtain ⟨t,inj,bound⟩ := order
  obtain ⟨b,hb,maximal⟩ := exists_max_image S t ne
  refine ⟨b,hb,(card_le_card ?_).trans (bound b (sub hb))⟩
  intro i hi
  obtain ⟨ib,io⟩ := mem_inter.mp hi
  obtain ⟨c,hc,ic⟩ := mem_biUnion.mp io
  obtain ⟨cb,cs⟩ := mem_erase.mp hc
  have lt : t c < t b := lt_of_le_of_ne (maximal c cs)
    (fun eq => cb (inj (sub cs) (sub hb) eq))
  exact mem_inter.mpr ⟨ib,mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨sub cs,lt⟩,ic⟩⟩

/-- A stress carried both by a single clique and by a sum on the
other cliques is carried by their common labels. -/
theorem stress_inter (e : E → I × I) (P : I → W)
    (b : Finset I) (S : Finset (Finset I)) :
    localStress e P b ⊓ (⨆ c ∈ S, localStress e P c) ≤
      localStress e P (b ∩ S.biUnion id) := by
  intro d hd
  obtain ⟨f,hf⟩ := (mem_iSup_finset_iff_exists_sum (localStress e P) d).mp hd.2
  refine ⟨hd.1.1,?_⟩
  intro x y h
  let z := fun a => if a ∈ edges e b then x a else y a
  have hx : d x = d z := hd.1.2 x z fun a ha => (if_pos ha).symm
  apply hx.trans
  rw [← hf,LinearMap.sum_apply,LinearMap.sum_apply]
  apply sum_congr rfl
  intro c hc
  apply (f c).property.2
  intro a ha
  unfold z
  split
  · rename_i hb
    obtain ⟨ib,jb⟩ := (mem_filter.mp hb).2
    obtain ⟨ic,jc⟩ := (mem_filter.mp ha).2
    exact h a (mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨ib,mem_biUnion.mpr ⟨c,hc,ic⟩⟩,
      mem_inter.mpr ⟨jb,mem_biUnion.mpr ⟨c,hc,jc⟩⟩⟩)
  · rfl

/-- The dimensions add on every subfamily. The full rank formula
is unnecessary for this direction. -/
theorem ordered_dimension (e : E → I × I) (P : I → W)
    (order : OrderedCover B)
    (small : ∀ b : Finset I, b.card ≤ 4 → localStress e P b = ⊥)
    {S : Finset (Finset I)} (sub : S ⊆ B) :
    finrank ℝ (⨆ b ∈ S, localStress e P b : Submodule ℝ (Dual ℝ (E → ℝ))) =
      ∑ b ∈ S, finrank ℝ (localStress e P b) := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases ne : S.Nonempty
    · obtain ⟨b,hb,bound⟩ := order.last sub ne
      have rec := ih (S.erase b) (erase_ssubset hb) ((erase_subset b S).trans sub)
      have inter := stress_inter e P b (S.erase b)
      rw [small _ bound] at inter
      have eq := Submodule.finrank_sup_add_finrank_inf_eq (localStress e P b)
        (⨆ c ∈ S.erase b, localStress e P c)
      rw [eq_bot_iff.mpr inter,rec] at eq
      conv_lhs => rw [← insert_erase hb,Finset.iSup_insert]
      rw [← add_sum_erase _ _ hb]
      simpa using eq
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp

/-- The dimension identity on the full edge set forces every stress
to split into terms supported on single bodies. -/
theorem split_of_dimension (e : E → I × I) (P : I → W)
    (order : OrderedCover B)
    (small : ∀ b : Finset I, b.card ≤ 4 → localStress e P b = ⊥)
    (dim : finrank ℝ (LinearMap.range (rates (K:=ℝ) e P)).dualAnnihilator ≤
      ∑ b ∈ B, finrank ℝ (localStress e P b)) :
    splits ℝ e P (bodySet B) := by
  rw [← ordered_dimension e P order small (Subset.refl B)] at dim
  have inc : (⨆ b ∈ B, localStress e P b) ≤
      (LinearMap.range (rates (K:=ℝ) e P)).dualAnnihilator :=
    iSup₂_le fun _ _ _ hd => hd.1
  apply le_trans (Submodule.eq_of_le_of_finrank_le inc dim).ge
  refine iSup₂_le fun b hb d hd => Submodule.subset_span ?_
  refine ⟨hd.1,↑b,⟨b,hb,rfl⟩,?_⟩
  intro x y h
  apply hd.2
  intro a ha
  exact h a (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2

end Ordered

section Graph
variable {n : ℕ} {F : Family (Edge n)} {p : Slot n → ℝ}
  {B : Finset (Finset (Fin n))}

/-- The body rank formula in additive form. The first term on the right
counts the uncovered edges, the excess multiplicities are on the left. -/
def BodyRank (F : Family (Edge n)) (B : Finset (Finset (Fin n))) : Prop :=
  spatial n F + ∑ a, (multiplicity (endpoints F) B a - 1) =
    (univ \ B.biUnion (edges (endpoints F))).card + ∑ b ∈ B, (3 * b.card - 6)

theorem full_dimension (gen : AlgebraicIndependent ℚ p) (F : Family (Edge n)) :
    spatial n F + finrank ℝ (LinearMap.range
      (rates (K:=ℝ) (endpoints F) (columnAt p))).dualAnnihilator =
        Fintype.card (Idx F) := by
  have total : subgraph (univ : Finset (Idx F)) = F := by
    funext a
    apply propext
    constructor
    · rintro ⟨i,rfl⟩
      exact i.val.property
    · intro ha
      exact ⟨⟨⟨a,ha⟩,mem_univ _⟩,rfl⟩
  have full : space (endpoints F) (columnAt p) univ =
      (LinearMap.range (rates (K:=ℝ) (endpoints F) (columnAt p))).dualAnnihilator := by
    ext d
    exact ⟨fun hd => hd.1,fun hd => ⟨hd,fun x y h =>
      congrArg d (funext fun a => h a (mem_univ _))⟩⟩
  have h := stress_dimension gen (univ : Finset (Idx F))
  rw [total,full,card_univ] at h
  exact h

/-- Subtracting the rank formula from the number of edges gives the
sum of the individual clique stress dimensions. -/
theorem BodyRank.dimensions (rank : BodyRank F B) (gen : AlgebraicIndependent ℚ p)
    (big : ∀ b ∈ B, 3 ≤ b.card) (clique : ∀ b ∈ B, incl (onSet b) F) :
    finrank ℝ (LinearMap.range (rates (K:=ℝ) (endpoints F) (columnAt p))).dualAnnihilator =
      ∑ b ∈ B, finrank ℝ (localStress (endpoints F) (columnAt p) b) := by
  have each : ∀ b ∈ B, 3 * b.card - 6 +
        finrank ℝ (localStress (endpoints F) (columnAt p) b) =
        (edges (endpoints F) b).card := by
    intro b hb
    have h := big b hb
    have := clique_dim gen b h (clique b hb)
    omega
  have count := Finset.sum_congr (rfl : B = B) each
  rw [sum_add_distrib,edge_count] at count
  have all := card_sdiff_add_card_eq_card (subset_univ (B.biUnion (edges (endpoints F))))
  rw [card_univ] at all
  change _ = Fintype.card (Idx F) at all
  have := full_dimension gen F
  unfold BodyRank at rank
  omega

/-- The graph case of the splitting statement for actual homogeneous
coordinates. `order` and `rank` are the two cover inputs. -/
theorem splits_of_rank (gen : AlgebraicIndependent ℚ p) (hn : 4 ≤ n)
    (big : ∀ b ∈ B, 3 ≤ b.card) (clique : ∀ b ∈ B, incl (onSet b) F)
    (order : OrderedCover B) (rank : BodyRank F B) :
    splits ℝ (endpoints F) (columnAt p) (bodySet B) :=
  split_of_dimension _ _ order
    (independent_small _ _ (endpoints_inj F) (oriented F) (independent_columns gen hn))
    (rank.dimensions gen big clique).le

/-- The five-label variation conclusion with no separate stress hypothesis. -/
theorem graph_onto_from_rank {ι : Type*} [Fintype ι]
    (gen : AlgebraicIndependent ℚ p) (N : ι → Fin n) (inj : Function.Injective N)
    (five : Fintype.card ι = 5)
    (avoid : ∀ b ∈ B, ¬ univ.image N ⊆ b)
    (big : ∀ b ∈ B, 3 ≤ b.card) (clique : ∀ b ∈ B, incl (onSet b) F)
    (order : OrderedCover B) (rank : BodyRank F B)
    (incident : ∀ S ⊆ B, ∀ i ∈ shared S,
      2 * incidentExcess (endpoints F) S i + 4 ≤ 3 * Variation.degree S i) :
    ∀ x : ι → ℝ, ∃ z ∈ Stress.lists (columnAt p) (bodySet B), ∀ i, z (N i) = x i := by
  have hn := Fintype.card_le_of_injective _ inj
  rw [five,Fintype.card_fin] at hn
  exact graph_onto gen N inj five avoid big clique
    (splits_of_rank gen (by omega) big clique order rank) incident

end Graph

end Graver.Divisor.BodyGraph

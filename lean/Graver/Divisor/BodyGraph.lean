import Graver.Divisor.Saturated
import Graver.Bridge.Interpolation
import Graver.Frame.Coordinates

/-! # Supported stresses and five-label variation at an actual placement -/

noncomputable section
namespace Graver.Divisor.BodyGraph
open Graver.Deletion Graver.Placement Variation Stress
open Module Submodule Spokes Complete Finset
open scoped Classical

section Support
variable {E I W : Type*} [Fintype E] [AddCommGroup W] [Module ℝ W]

def restrict (U : Finset E) : (E → ℝ) →ₗ[ℝ] (U → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun i : U => i.val)

omit [Fintype E] in
theorem onto_restrict (U : Finset E) : Function.Surjective (restrict U) := by
  intro x
  exact ⟨Function.extend (fun i : U => i.val) x 0,
    funext fun i => Subtype.val_injective.extend_apply x 0 i⟩

/-- The annihilator of the restricted rates pulls back to precisely
the subspace of global stresses supported on the given edge set. -/
theorem restrict_space (e : E → I × I) (P : I → W) (U : Finset E) :
    (LinearMap.range ((restrict U).comp (rates e P))).dualAnnihilator.map
      (restrict U).dualMap = space e P U := by
  ext d
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨(mem_dualAnnihilator _).mpr ?_,?_⟩
    · rintro _ ⟨u,rfl⟩
      exact (mem_dualAnnihilator _).mp hg _ ⟨u,rfl⟩
    · intro x y h
      exact congrArg g (show restrict U x = restrict U y from funext fun i => h i i.property)
  · intro hd
    obtain ⟨g,hg⟩ := (restrict U).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (onto_restrict U))
    have eq (x : E → ℝ) : d (g (restrict U x)) = d x := by
      apply hd.2
      intro i hi
      exact congrFun (LinearMap.congr_fun hg (restrict U x)) ⟨i,hi⟩
    refine ⟨d.comp g,(mem_dualAnnihilator _).mpr ?_,LinearMap.ext eq⟩
    rintro _ ⟨u,rfl⟩
    exact (eq (rates e P u)).trans ((mem_dualAnnihilator _).mp hd.1 _ ⟨u,rfl⟩)

theorem restrict_dim (e : E → I × I) (P : I → W) (U : Finset E) :
    finrank ℝ (LinearMap.range ((restrict U).comp (rates e P))) +
      finrank ℝ (space e P U) = U.card := by
  have inj : Function.Injective (restrict U).dualMap := by
    intro d d' eq
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := onto_restrict U x
    exact LinearMap.congr_fun eq y
  let R := LinearMap.range ((restrict U).comp (rates e P))
  have hd := (R.dualAnnihilator.equivMapOfInjective (restrict U).dualMap inj).finrank_eq
  rw [← restrict_space,← hd]
  simpa using Subspace.finrank_add_finrank_dualAnnihilator_eq R
end Support


open Graver.Deletion.Cross
variable {n : ℕ} {F : Family (Edge n)} {p : Slot n → ℝ}

abbrev Idx (F : Family (Edge n)) := {a // F a}

/-- The subgraph represented by a subset of the sampled edges. -/
def subgraph (U : Finset (Idx F)) : Family (Edge n) := fun a => ∃ i : U, i.val.val = a

def rowEval (p : Slot n → ℝ) (U : Finset (Idx F)) :
    Dual ℝ (Slot n → ℝ) →ₗ[ℝ] (U → ℝ) where
  toFun d i := -d (One.testRow false p i.val.val)
  map_add' := by intro d g; funext i; simp [add_comm]
  map_smul' := by intro c d; funext i; simp

theorem rowEval_ker (p : Slot n → ℝ) (U : Finset (Idx F)) :
    LinearMap.ker (rowEval p U) = (dist p (subgraph U)).dualAnnihilator := by
  ext d
  rw [mem_dualAnnihilator]
  constructor
  · intro h
    have le : dist p (subgraph U) ≤ LinearMap.ker d := by
      apply span_le.mpr
      rintro _ ⟨a,⟨i,rfl⟩,rfl⟩
      exact neg_eq_zero.mp (congrFun (LinearMap.mem_ker.mp h) i)
    exact fun y hy => le hy
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact neg_eq_zero.mpr (h _ (subset_span ⟨i.val.val,⟨i,rfl⟩,rfl⟩))

theorem eval_range (p : Slot n → ℝ) (U : Finset (Idx F)) :
    LinearMap.range ((restrict U).comp (rates (endpoints F) (columnAt p))) =
      LinearMap.range (rowEval p U) := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨v,hv,eq⟩ := augment (columnAt p) Last (fun _ => rfl) u
    refine ⟨pairing n (ordinary v),?_⟩
    funext i
    have h := Graver.Deletion.evaluation p (ordinary v) i.val.val
    rw [unlift v hv,eq] at h
    exact h.symm
  · rintro ⟨d,rfl⟩
    obtain ⟨w,rfl⟩ := (pairing n).surjective d
    exact ⟨field p w,funext fun i => Graver.Deletion.evaluation p w i.val.val⟩

/-- The stress dimension identity on every subset of graph edges,
with spatial rank over the rational function field. -/
theorem stress_dimension (gen : AlgebraicIndependent ℚ p) (U : Finset (Idx F)) :
    spatial n (subgraph U) + finrank ℝ (space (endpoints F) (columnAt p) U) = U.card := by
  have h := restrict_dim (endpoints F) (columnAt p) U
  rw [eval_range] at h
  have hr := (rowEval p U).finrank_range_add_finrank_ker
  rw [rowEval_ker] at hr
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (dist p (subgraph U))
  change rowRank ℝ (One.testRow false p) (subgraph U) + _ = _ at hd
  rw [spatial_rank gen] at hd
  have eq := (pairing n).finrank_eq
  rw [← eq,← hd] at hr
  rw [← Nat.add_right_cancel hr]
  exact h


theorem body_clique (b : Finset (Fin n)) (clique : incl (onSet b) F) :
    subgraph (edges (endpoints F) b) = onSet b := by
  funext a
  apply propext
  constructor
  · rintro ⟨i,rfl⟩
    exact (mem_filter.mp i.property).2
  · intro h
    exact ⟨⟨⟨a,clique a h⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩

theorem clique_dim (gen : AlgebraicIndependent ℚ p) (b : Finset (Fin n))
    (big : 3 ≤ b.card) (clique : incl (onSet b) F) :
    3 * b.card + finrank ℝ (localStress (endpoints F) (columnAt p) b) =
      6 + (edges (endpoints F) b).card := by
  have h := stress_dimension gen (edges (endpoints F) b)
  rw [body_clique b clique,Complete.formula (spatial_rules n),if_neg (by omega)] at h
  unfold localStress
  omega

theorem inside_covered {S : Finset (Finset (Fin n))} {b} (hb : b ∈ S) : b ⊆ Variation.covered S := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hi⟩⟩⟩

theorem union_upper (gen : AlgebraicIndependent ℚ p) (F : Family (Edge n))
    {S : Finset (Finset (Fin n))} (big : ∀ b ∈ S, 3 ≤ b.card) (nonempty : S.Nonempty) :
    (S.biUnion (edges (endpoints F))).card + 6 ≤ 3 * (Variation.covered S).card +
      finrank ℝ (space (endpoints F) (columnAt p) (S.biUnion (edges (endpoints F)))) := by
  obtain ⟨b,hb⟩ := nonempty
  have cnt := (big b hb).trans (card_le_card (inside_covered hb))
  have hs : incl (subgraph (S.biUnion (edges (endpoints F)))) (onSet (Variation.covered S)) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨d,hd,hi⟩ := mem_biUnion.mp i.property
    obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
    exact ⟨inside_covered hd hx,inside_covered hd hy⟩
  have upper := (spatial n).mono hs
  rw [Complete.formula (spatial_rules n),if_neg (by omega)] at upper
  have := stress_dimension gen (S.biUnion (edges (endpoints F)))
  omega


theorem independent_columns (gen : AlgebraicIndependent ℚ p) (hn : 4 ≤ n)
    (S : Finset (Fin n)) (small : S.card ≤ 4) :
    LinearIndependent ℝ (fun i : S => columnAt p i) := by
  obtain ⟨T,hst,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) small
    (show 4 ≤ (univ : Finset (Fin n)).card by simpa)
  let e := T.orderIsoOfFin ht
  let a : Fin 4 → Fin n := fun k => (e k).val
  have ha : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨L,hL⟩ := fourColumns gen a ha
  have li : LinearIndependent ℝ basisFrame := by
    have h : basisFrame = (Pi.basisFun ℝ (Fin 4) : Fin 4 → Vec) := by
      funext i j
      simp [basisFrame,Pi.single_apply,eq_comm]
    rw [h]
    exact (Pi.basisFun ℝ (Fin 4)).linearIndependent
  let r : S → Fin 4 := fun i => e.symm ⟨i.val,hst i.property⟩
  have ir : Function.Injective r := fun _ _ h => Subtype.ext (congrArg (fun t : T => t.val) (e.symm.injective h))
  have eq : (L.toLinearMap ∘ basisFrame) ∘ r = fun i : S => columnAt p i := by
    funext i
    change L (basisFrame (r i)) = _
    rw [hL]
    simp [a,r]
  rw [← eq]
  exact (li.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)).comp r ir

theorem endpoints_inj (F : Family (Edge n)) : Function.Injective (endpoints F) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem oriented (F : Family (Edge n)) (a : Idx F) :
    (endpoints F a).swap ∉ Set.range (endpoints F) := by
  rintro ⟨b,hb⟩
  have h : (endpoints F b).1 < (endpoints F b).2 := b.val.property
  rw [hb] at h
  exact (not_lt_of_ge (le_of_lt a.val.property)) h


/-- Variation of the five labels for actual graph edges at a generic placement. -/
theorem graph_onto {ι : Type*} [Fintype ι] {B : Finset (Finset (Fin n))}
    (gen : AlgebraicIndependent ℚ p) (N : ι → Fin n) (inj : Function.Injective N)
    (five : Fintype.card ι = 5)
    (avoid : ∀ b ∈ B, ¬ univ.image N ⊆ b)
    (big : ∀ b ∈ B, 3 ≤ b.card) (clique : ∀ b ∈ B, incl (onSet b) F)
    (split : Stress.splits ℝ (endpoints F) (columnAt p) (bodySet B))
    (incident : ∀ S ⊆ B, ∀ i ∈ shared S,
      2 * incidentExcess (endpoints F) S i + 4 ≤ 3 * Variation.degree S i) :
    ∀ x : ι → ℝ, ∃ z ∈ Stress.lists (columnAt p) (bodySet B), ∀ i, z (N i) = x i := by
  have cap := Fintype.card_le_of_injective _ inj
  rw [five,Fintype.card_fin] at cap
  have ind := independent_columns gen (by omega)
  apply Variation.onto N inj five avoid _ _ ind
  intro S sub hn sat
  exact union_budget (endpoints F) (columnAt p) split sub hn sat
    (independent_small _ _ (endpoints_inj F) (oriented F) ind)
    (fun b hb => (clique_dim gen b (big b hb) (clique b hb)).le)
    (union_upper gen F (fun b hb => big b (sub hb)) hn)
    (incidentExcess (endpoints F) S) (edge_ends _ (oriented F) S) (incident S sub)

end Graver.Divisor.BodyGraph

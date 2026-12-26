import Graver.Frame.Isolated
import Graver.Bridge.AllMotions

/-! The interpolation defect at a five-spoke center and the induced
scalar condition on the twice deleted system. -/

noncomputable section
namespace Graver.Twin
open Spokes Complete Generic Bridge Spatial Stack Module Submodule Finset
open scoped Classical

variable {n : ℕ} {G : Family (Edge n)} {i j : Fin n}
abbrev Five (G : Family (Edge n)) (i : Fin n) :=
  Frame (Label G i) (FieldAt n) (Aug n)

def defect (p : Five G i) : Velocity n →ₗ[FieldAt n] Aug n :=
  ∑ a, p.δ a • augment a.val

def test (p : Five G i) := (P i).comp (defect p)

def Fits (G : Family (Edge n)) (i : Fin n) (u : Velocity n) : Prop :=
  ∃ T : Rate (FieldAt n) (Aug n) →ₗ[FieldAt n] Aug n,
      ∀ a : Label G i, T (P a.val) = augment a.val u

theorem fit_iff (p : Five G i) (hp : ∀ a, p.P a = P a.val) (u : Velocity n) :
    Fits G i u ↔ defect p u = 0 := by
  have eq : defect p u = ∑ a, p.δ a • augment a.val u := by
    simp only [defect,LinearMap.sum_apply,LinearMap.smul_apply]
  rw [eq]
  constructor
  · rintro ⟨T,t⟩
    simp_rw [← t,← hp,← map_smul T]
    rw [← map_sum,p.dep,map_zero]
  intro d
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Label G i) by rw [p.size]; decide)
  obtain ⟨b,hb⟩ := p.gen a
  let T := b.constr (FieldAt n) (fun k => augment k.val.val u)
  have rest (k : Label G i) (hk : k ≠ a) : T (p.P k) = augment k.val u := by
    rw [← hb ⟨k,hk⟩]
    exact b.constr_basis (FieldAt n) (fun l => augment l.val.val u) ⟨k,hk⟩
  refine ⟨T,fun k => ?_⟩
  rw [← hp]
  by_cases hk : k = a
  · subst k
    have h : ∑ k, p.δ k • (T (p.P k) - augment k.val u) = 0 := by
      simp_rw [smul_sub,← map_smul T]
      rw [Finset.sum_sub_distrib,← map_sum,p.dep,map_zero,d,sub_zero]
    rw [sum_eq_single_of_mem a (mem_univ a)] at h
    · exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (p.nz a))
    · intro k _ hn
      simp [rest k hn]
  exact rest k hk

theorem test_eq (p : Five G i) (hp : ∀ a, p.P a = P a.val) (u : Velocity n) :
    test p u = ∑ a, p.δ a * (-pairRate i a.val u) := by
  have zero : ∑ a, p.δ a * P a.val (augment i u) = 0 := by
    have eq := LinearMap.congr_fun p.dep (augment i u)
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hp,LinearMap.zero_apply] using eq
  simp only [test,LinearMap.comp_apply,defect,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,
    map_smul,smul_eq_mul]
  rw [← add_zero (∑ a, _),← zero,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_add,P_apply,P_apply]
  exact congrArg (p.δ k * ·) (mixed _ _ _)

theorem not_neighbor (h : FirstFailure n) (w : Witness G)
    (li : valence G i = 5) (lj : valence G j = 5) (ai : ¬ HasPivot G i) :
    j ∉ neighbors G i := by
  intro hj
  have := Stack.isolated h w li ai (v:=j) (by simpa [neighbors] using hj)
  omega

theorem edge_rate {a b : Fin n} {e : Edge n} (ne : a ≠ b)
    (ha : touches e a) (hb : touches e b) (u : Velocity n) :
    pairRate a b u = u (loadRow e) := by
  rw [← pair_value]
  rcases ha with s|s <;> rcases hb with t|t
  · exact (ne (s.symm.trans t)).elim
  · rw [s,t]
  · rw [t,s,exchange]
  · exact (ne (s.symm.trans t)).elim

theorem star_zero {a : Fin n} (m : a ∈ neighbors G i) {u : Velocity n}
    (hu : u ∈ velocities G) : pairRate i a u = 0 := by
  obtain ⟨ne,e,he,s,t⟩ := (One.graph_adj _ _ _).mp m
  exact (edge_rate ne s t u).trans (killEdge hu he)

theorem star_after (ij : i ≠ j) (off : j ∉ neighbors G i) :
    neighbors (without G j) i = neighbors G i := by
  rw [deleted_neighbors (Ne.symm ij),erase_eq_of_not_mem off]

theorem test_zero (p : Five G i) (hp : ∀ a, p.P a = P a.val)
    (ij : i ≠ j) (off : j ∉ neighbors G i) {u : Velocity n} (hu : u ∈ velocities (without G j)) :
    test p u = 0 := by
  rw [test_eq p hp]
  apply sum_eq_zero
  intro a _
  have ha : a.val ∈ neighbors (without G j) i := by rw [star_after ij off]; exact a.property
  rw [star_zero ha hu,neg_zero,mul_zero]

theorem delete_zero (p : Five G i) (hp : ∀ a, p.P a = P a.val)
    (h : FirstFailure n) (w : Witness G) (li : valence G i = 5) (ai : ¬ HasPivot G i)
    {u : Velocity n} (hu : u ∈ velocities (without G i)) : test p u = 0 := by
  have eq := (fit_iff p hp u).mp (all_affine h w li ai u hu)
  rw [test,LinearMap.comp_apply,eq,map_zero]

theorem free_test_nonzero (p : Five G i) (hp : ∀ a, p.P a = P a.val)
    {D : Family (Edge n)} (same : neighbors D i = neighbors G i)
    (rD : spatial n D = size D) :
    ∃ u ∈ velocities (without D i), test p u ≠ 0 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Label G i) by rw [p.size]; decide)
  let T := (neighbors G i).erase a.val
  let H := keep D i T

  have hn : neighbors H i = T := keep_neighbors (by rw [same]; exact erase_subset _ _)
  have rH := rank_bound (spatial n) H
  have lt : spatial n H < spatial n D := by
    have sD := partition D i
    have sH := partition H i
    have eq : without H i = without D i := keep_old _ _ _
    rw [← card_neighbors,same] at sD
    rw [eq,← card_neighbors,hn,show T = _ from rfl,card_erase_of_mem a.property] at sH
    have here := card_pos.mpr (show (neighbors G i).Nonempty from ⟨_,a.property⟩)
    omega
  obtain ⟨e,he,hr⟩ := (spatial n).augment univ.toList (by simp) lt
  have miss : ¬ (spatial n).spans H e := by unfold Spokes.Rank.spans; omega
  have eh : ¬ H e := fun m => miss ((spatial n).spans_of_mem m)
  obtain ⟨u,hu,ue⟩ := separate miss
  have main : touches e i ∧ touches e a.val := by
    by_contra bad
    apply eh
    refine ⟨he,fun hi b bi hb => mem_erase.mpr ⟨fun eq => bad ⟨hi,eq ▸ hb⟩,?_⟩⟩
    rw [← same]
    exact (One.graph_adj _ _ _).mpr ⟨Ne.symm bi,e,he,hi,hb⟩
  refine ⟨u,?_,?_⟩
  · have inc : incl (without D i) H := fun _ hz => ⟨hz.1,fun hi => (hz.2 hi).elim⟩
    exact (mem_dualAnnihilator _).mpr fun _ hx => (mem_dualAnnihilator _).mp hu _
      (rows_mono (Zero.row false) inc hx)
  rw [test_eq p hp,sum_eq_single_of_mem a (mem_univ a)]
  · have ne : i ≠ a.val := ((One.graph_adj _ _ _).mp a.property).1
    rw [edge_rate ne main.1 main.2,ue]
    exact mul_ne_zero (p.nz _) (neg_ne_zero.mpr one_ne_zero)
  · intro b _ ba
    have hb : b.val ∈ neighbors H i := by
      rw [hn]
      exact mem_erase.mpr ⟨fun eq => ba (Subtype.ext eq),b.property⟩
    rw [star_zero hb hu,neg_zero,mul_zero]

theorem test_nonzero (p : Five G i) (hp : ∀ a, p.P a = P a.val)
    (h : FirstFailure n) (w : Witness G) (ij : i ≠ j) (off : j ∉ neighbors G i) :
    ∃ u ∈ velocities (doubleDelete G j i), test p u ≠ 0 := by
  apply free_test_nonzero p hp (star_after ij off)
  rw [h.isolated _ j (fun _ he => he.2),w.hereditary (fun _ he => he.1)]

theorem vel_iff (D : Family (Edge n)) (u : Velocity n) :
    u ∈ velocities D ↔ ∀ e, D e → u (loadRow e) = 0 := by
  refine ⟨fun hu _ he => killEdge hu he,fun h => ?_⟩
  apply (mem_dualAnnihilator _).mpr
  change bars D ≤ LinearMap.ker u
  exact span_le.mpr (by rintro _ ⟨e,he,rfl⟩; exact h e he)

theorem vel_anti {D H : Family (Edge n)} (inc : incl D H) : velocities H ≤ velocities D :=
  fun u hu => (vel_iff _ u).mpr fun e he => killEdge hu (inc e he)

theorem flex_size (D : Family (Edge n)) :
    spatial n D + finrank (FieldAt n) (velocities D) = finrank (FieldAt n) (Loads n) :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq (bars D)

set_option maxHeartbeats 900000 in
theorem sum_size (h : FirstFailure n) (w : Witness G)
    (li : valence G i = 5) (ij : i ≠ j) (off : j ∉ neighbors G i) :
    finrank (FieldAt n) (velocities (without G i) ⊔ velocities (without G j) :
      Submodule (FieldAt n) (Velocity n)) + 1 =
    finrank (FieldAt n) (velocities (doubleDelete G j i)) := by
  have eq : velocities (without G i) ⊓ velocities (without G j) = velocities G := by
    refine le_antisymm ?_ (le_inf (vel_anti (fun _ m => m.1)) (vel_anti (fun _ m => m.1)))
    intro u hu
    apply (vel_iff _ u).mpr
    intro e he
    by_cases hi : touches e i
    · have hj : ¬ touches e j := fun hj =>
        off ((One.graph_adj _ _ _).mpr ⟨ij,e,he,hi,hj⟩)
      exact killEdge hu.2 ⟨he,hj⟩
    exact killEdge hu.1 ⟨he,hi⟩
  have s := Submodule.finrank_sup_add_finrank_inf_eq (velocities (without G i)) (velocities (without G j))
  rw [eq] at s
  have rD : spatial n (doubleDelete G j i) = size (doubleDelete G j i) := by
    rw [h.isolated _ i (fun _ he => he.2),w.hereditary (fun _ he => he.1.1)]
  have rj : spatial n (without G j) = size (without G j) := by
    rw [h.isolated _ j (fun _ he => he.2),w.hereditary (fun _ he => he.1)]
  have ss := partition (without G j) i
  rw [← card_neighbors,star_after ij off,card_neighbors,li] at ss
  have rd : spatial n (doubleDelete G j i) + 5 = spatial n (without G j) := by
    rw [rD,rj,add_comm]
    exact ss
  have hB := flex_size G
  have hi := flex_size (without G i)
  have hj := flex_size (without G j)
  have hd := flex_size (doubleDelete G j i)
  have total := stress_line h w li
  have del := deletion_rank h w i
  have arith (a b c d e f g m r k : ℕ)
      (u : a + b = c + d) (v : e + 5 = f)
      (p : g + b = m) (q : r + c = m) (s : f + d = m) (z : e + k = m)
      (t : g + 1 = r + 5) : a + 1 = k := by omega
  rw [li] at del
  exact arith _ _ _ _ _ _ _ _ _ _ s rd hB hi hj hd (total.trans del.symm)

set_option maxHeartbeats 900000 in
/-- The sum of the two once-deleted motion spaces has codimension
one in the twice-deleted space. Either scalar equation cuts it out. -/
theorem common_test (h : FirstFailure n) (w : Witness G) (ij : i ≠ j)
    (li : valence G i = 5) (lj : valence G j = 5)
    (ai : ¬ HasPivot G i) (aj : ¬ HasPivot G j)
    (p : Five G i) (hp : ∀ a, p.P a = P a.val)
    (q : Five G j) (hq : ∀ a, q.P a = P a.val)
    (u : Velocity n) (hu : u ∈ velocities (doubleDelete G j i))
    (eq : test p u = 0) : test q u = 0 := by
  let V := velocities (doubleDelete G j i)
  let W := velocities (without G i) ⊔ velocities (without G j)
  have off := not_neighbor h w li lj ai
  have sub : W ≤ V ⊓ LinearMap.ker (test p) := by
    refine le_inf (sup_le ?_ ?_) ?_
    · exact vel_anti fun _ he => ⟨he.1.1,he.2⟩
    · exact vel_anti fun _ he => he.1
    exact sup_le (fun _ m => delete_zero p hp h w li ai m) (fun _ m => test_zero p hp ij off m)
  obtain ⟨z,hz,nz⟩ := test_nonzero p hp h w ij off
  have lt : V ⊓ LinearMap.ker (test p) < V :=
    ⟨inf_le_left,fun rev => nz (rev hz).2⟩
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  have cnt : finrank (FieldAt n) W + 1 = finrank (FieldAt n) V := sum_size h w li ij off
  have full := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have kill : W ≤ LinearMap.ker (test q) :=
    sup_le (fun _ m => test_zero q hq ij.symm (not_neighbor h w lj li aj) m)
      (fun _ m => delete_zero q hq h w lj aj m)
  rw [full] at kill
  exact kill ⟨hu,eq⟩

end Graver.Twin

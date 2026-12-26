import Graver.Recipients.RankOne

/-! From rank one of the linear rows to the activity conclusions. -/
noncomputable section
namespace Graver.Recipients
open Stack Spatial Generic Module Finset Submodule
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
  [FiniteDimensional (FieldAt n) W] {A B : Finset (Fin n)}

def active (c : B → FieldAt n) := B.filter fun i => ∃ hi : i ∈ B, c ⟨i,hi⟩ ≠ 0

theorem active_sub (c : B → FieldAt n) : active c ⊆ B := filter_subset _ _

theorem active_iff (c : B → FieldAt n) (b : B) : b.val ∈ active c ↔ c b ≠ 0 := by
  constructor
  · intro h
    obtain ⟨_,nz⟩ := (mem_filter.mp h).2
    exact nz
  exact fun h => mem_filter.mpr ⟨b.property,b.property,h⟩

omit [FiniteDimensional (FieldAt n) W] in
theorem onto_of_four {d : W →ₗ[FieldAt n] DualCol n}
    (rank : finrank (FieldAt n) (LinearMap.range d) = 4) : Function.Surjective d := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact rank.trans (dual_dimension n).symm

namespace StackHyp
variable {x : Col n} {Q : W →ₗ[FieldAt n] Form n}
    {M : B → W →ₗ[FieldAt n] DualCol n} (g : StackHyp A B x Q M)
    {c : B → FieldAt n} {d : W →ₗ[FieldAt n] DualCol n}
    (eq : ∀ b, M b = c b • d)
include g eq

omit [FiniteDimensional (FieldAt n) W] in
theorem active_off (onto : Function.Surjective d) : Disjoint A (active c) := by
  apply Finset.disjoint_left.mpr
  intro i ia act
  let b : B := ⟨i,active_sub c act⟩
  obtain ⟨z,hz⟩ := four_eval g.four {i} (by simp) (fun _ => 1)
  obtain ⟨w,hw⟩ := onto z
  have e := g.extra w b
  rw [g.diag w _ ia,eq b,LinearMap.smul_apply,hw,LinearMap.smul_apply,smul_eq_mul,
    show z (P b.val) = 1 from hz ⟨i,mem_singleton_self _⟩,mul_one] at e
  exact (active_iff c b).mp act ((mul_eq_zero.mp e.symm).resolve_left (by norm_num))

theorem active_lower (onto : Function.Surjective d) (small : (active c).card ≤ 4) :
    (active c).card ≤ finrank (FieldAt n) (LinearMap.range Q) := by
  let S := active c
  let f : S → B := fun b => ⟨b.val,active_sub c b.property⟩
  have nz (b : S) : c (f b) ≠ 0 := (active_iff c (f b)).mp b.property
  let L : LinearMap.range Q →ₗ[FieldAt n] (S → FieldAt n) :=
    { toFun := fun q i => q.val (P i.val) (P i.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ontoL : Function.Surjective L := by
    intro u
    obtain ⟨z,hz⟩ := four_eval g.four S small (fun b => u b / (2 * c (f b)))
    obtain ⟨w,hw⟩ := onto z
    refine ⟨⟨Q w,w,rfl⟩,funext fun b => ?_⟩
    change Q w (P (f b).val) (P (f b).val) = u b
    rw [g.extra,eq,LinearMap.smul_apply,hw,LinearMap.smul_apply,smul_eq_mul]
    change 2 * (c (f b) * z (P b.val)) = u b
    rw [hz,← mul_assoc,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (nz b))]
  have dim := LinearMap.finrank_range_le L
  rw [LinearMap.range_eq_top.mpr ontoL,finrank_top,Module.finrank_pi,Fintype.card_coe] at dim
  exact dim

omit [FiniteDimensional (FieldAt n) W] in
theorem active_upper (off : Disjoint A (active c)) :
    finrank (FieldAt n) (LinearMap.range Q) ≤ Spokes.Shared.capacity (A ∩ B).card -
      ((4 - (A ∩ B).card) + (5 - (A ∩ B).card - (active c).card)) := by
  have sub : active c ⊆ B \ A := fun _ hi => mem_sdiff.mpr
    ⟨active_sub c hi,fun ha => Finset.disjoint_left.mp off ha hi⟩
  have inactive (b : B) (no : b.val ∉ active c) (w : W) : M b w = 0 := by
    have zero : c b = 0 := by_contra (fun nz => no ((active_iff c b).mpr nz))
    rw [eq,zero,zero_smul,LinearMap.zero_apply]
  have bound := projected_bound A (A ∩ B) ((B \ A) \ active c) g.four inter_subset_left
    (Disjoint.mono_right sdiff_subset disjoint_sdiff_self_right) (LinearMap.range Q)
    (by rintro _ ⟨w,rfl⟩; exact g.sym w)
    (by rintro _ ⟨w,rfl⟩; exact g.diag w)
    (by
      rintro _ ⟨w,rfl⟩ i hi
      obtain ⟨hi,out⟩ := mem_sdiff.mp hi
      let b : B := ⟨i,(mem_sdiff.mp hi).1⟩
      change Q w (P b.val) (P b.val) = _
      rw [g.extra,inactive b out,LinearMap.zero_apply,mul_zero])
    (by
      rintro _ ⟨w,rfl⟩ i hi z
      obtain ⟨ha,hb⟩ := mem_inter.mp hi
      let b : B := ⟨i,hb⟩
      change Q w (P b.val) z = _
      rw [g.agree w b ha,inactive b (Finset.disjoint_left.mp off ha),LinearMap.zero_apply])
  rw [card_sdiff sub] at bound
  have cnt := card_sdiff_add_card_inter B A
  rw [inter_comm,g.five] at cnt
  have t : (A ∩ B).card ≤ 4 := g.four ▸ card_le_card inter_subset_left
  have e : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 ∨ (A ∩ B).card = 2 ∨
      (A ∩ B).card = 3 ∨ (A ∩ B).card = 4 := by omega
  unfold Spokes.Shared.capacity
  rcases e with he|he|he|he|he <;> rw [he] at cnt bound ⊢ <;> omega

theorem consequences :
    Disjoint A B ∧ 2 ≤ (active c).card ∧
      (finrank (FieldAt n) (LinearMap.range d) = 3 ∨ Function.Surjective d) := by
  have t : (A ∩ B).card ≤ 4 := g.four ▸ card_le_card inter_subset_left
  have generic := g.kernel (LinearMap.ker d) (by
    intro w hw b
    rw [eq,LinearMap.smul_apply,LinearMap.mem_ker.mp hw,smul_zero])
  have rank := d.finrank_range_add_finrank_ker
  rw [g.dim,add_comm] at rank
  have inactive (h : finrank (FieldAt n) (LinearMap.range d) = 4) :
      (A ∩ B).card + (active c).card ≤ 5 := by
    have sub : (A ∩ B) ∪ active c ⊆ B := union_subset inter_subset_right (active_sub c)
    have le := card_le_card sub
    rw [card_union_of_disjoint (Disjoint.mono_left inter_subset_left (g.active_off eq (onto_of_four h))),
      g.five] at le
    exact le
  have points (h : (A ∩ B).card = 0 ∨ finrank (FieldAt n) (LinearMap.range d) = 4) :
      finrank (FieldAt n) (LinearMap.range Q) ≤ Spokes.Shared.capacity (A ∩ B).card -
        ((4 - (A ∩ B).card) + (5 - (A ∩ B).card - (active c).card)) := by
    apply g.active_upper eq
    rcases h with h|h
    · exact Disjoint.mono_right (active_sub c) (Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp h))
    exact g.active_off eq (onto_of_four h)
  obtain ⟨z,m,r⟩ := Spokes.Shared.activity t generic (.inr rank) g.quadrics inactive points (by
    intro one four
    have small := inactive four
    have lower := g.active_lower eq (onto_of_four four) (by omega)
    omega)
  exact ⟨Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z),m,r.imp_right onto_of_four⟩

omit g eq [FiniteDimensional (FieldAt n) W] in
theorem separates {B : Finset (Fin n)} (large : 4 ≤ B.card)
    (z : DualCol n) (kill : ∀ b : B, z (P b.val) = 0) : z = 0 := by
  obtain ⟨U,sub,four⟩ := exists_subset_card_eq large
  obtain ⟨e,he⟩ := Generic.fourBasis (show Fintype.card ↥U = 4 by simp [four])
    (fun i : U => i.val) Subtype.val_injective
  apply e.ext
  intro i
  rw [he,LinearMap.zero_apply]
  exact kill ⟨i.val,sub i.property⟩

def jointEval (c : B → FieldAt n) :
    (DualCol n × FieldAt n) →ₗ[FieldAt n] (B → FieldAt n) where
  toFun z b := z.1 (P b.val) + z.2 * c b
  map_add' := by intros; funext b; simp [add_mul]; ring
  map_smul' := by intros; funext b; simp; ring

theorem invertible : Function.Bijective (jointEval c) := by
  have inj : Function.Injective (jointEval c) := by
    intro u v h
    have w (b : B) : u.1 (P b.val) + u.2 * c b = v.1 (P b.val) + v.2 * c b := congrFun h b
    have eq2 : u.2 = v.2 := by
      by_contra bad
      apply g.no_form eq ((v.2 - u.2)⁻¹ • (u.1 - v.1))
      intro b
      rw [LinearMap.smul_apply,smul_eq_mul,LinearMap.sub_apply,
        ← div_eq_inv_mul,div_eq_iff (sub_ne_zero.mpr (Ne.symm bad))]
      linear_combination w b
    have zero : u.1 - v.1 = 0 := by
      apply separates (B:=B) (by rw [g.five]; decide)
      intro b
      rw [LinearMap.sub_apply]
      have h' := w b
      rw [eq2] at h'
      exact sub_eq_zero.mpr (add_right_cancel h')
    exact Prod.ext (sub_eq_zero.mp zero) eq2
  refine ⟨inj,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,dual_dimension,
    Module.finrank_self,Module.finrank_pi,Fintype.card_coe,g.five]

omit eq in
/-- The activity theorem assuming the polynomial rank-one conclusion
and the graph stack hypotheses, with all generic counts proved here. -/
theorem activity (one : RankOne M) :
    Disjoint A B ∧ ∃ (c : B → FieldAt n) (d : W →ₗ[FieldAt n] DualCol n),
      (∀ b, M b = c b • d) ∧ 2 ≤ (active c).card ∧
      (finrank (FieldAt n) (LinearMap.range d) = 3 ∨ Function.Surjective d) ∧
      Function.Bijective (jointEval c) := by
  obtain ⟨c,b,_,hc⟩ := g.factor one
  obtain ⟨dis,two,rank⟩ := g.consequences hc
  exact ⟨dis,c,M b,hc,two,rank,g.invertible hc⟩

end StackHyp

end Graver.Recipients

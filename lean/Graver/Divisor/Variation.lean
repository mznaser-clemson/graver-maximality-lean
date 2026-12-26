import Graver.Divisor.Stress

/-! # Varying a five-set by successive interpolation

We avoid the dual dependence step in the variation argument. A subfamily
has a removable body when at most four of its labels are shared or
prescribed. A maximal subfamily with no removable body is saturated.
Counting rules out such a subfamily. The order of removal, reversed,
extends the prescribed scalar values.
-/

namespace Graver.Divisor.Variation
open Finset Module

variable {I : Type*} [DecidableEq I] [Fintype I]

def degree (S : Finset (Finset I)) (i : I) : ℕ := (S.filter (i ∈ ·)).card
def shared (S : Finset (Finset I)) : Finset I := univ.filter (fun i => 2 ≤ degree S i)
def fixed (S : Finset (Finset I)) (N b : Finset I) : Finset I := b ∩ (N ∪ shared S)

/-- A subfamily cannot be enlarged with each new body using at least
five shared labels of the enlarged family. -/
def Saturated (B S : Finset (Finset I)) : Prop :=
  ∀ T ⊆ B, S ⊆ T → (∀ b ∈ T, b ∉ S → 5 ≤ (b ∩ shared T).card) → T ⊆ S

/-- Twice the union rank bound after subtracting the number of distinct
labels, and twice the incident-edge estimate. The integer p(i) is the
excess multiplicity at the shared label i. -/
def Budget (S : Finset (Finset I)) : Prop :=
  ∃ p : I → ℕ,
    6 * (∑ i ∈ shared S, degree S i) ≤
      6 * (shared S).card + (∑ i ∈ shared S, p i) + 12 * (S.card - 1) ∧
    ∀ i ∈ shared S, 2 * p i + 4 ≤ 3 * degree S i

theorem budget_bound {S : Finset (Finset I)} (h : Budget S) :
    5 * (∑ i ∈ shared S, degree S i) ≤ 24 * (S.card - 1) := by
  obtain ⟨p,hr,hi⟩ := h
  have hh : ∑ i ∈ shared S, (2 * p i + 12) ≤ ∑ i ∈ shared S, 7 * degree S i := by
    apply sum_le_sum
    intro i h
    have := hi i h
    have hd : 2 ≤ degree S i := (mem_filter.mp h).2
    omega
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← mul_sum] at hh
  omega

theorem count (S : Finset (Finset I)) (N : Finset I) :
    ∑ b ∈ S, (fixed S N b).card ≤ N.card + ∑ i ∈ shared S, degree S i := by
  have eq : ∑ b ∈ S, (fixed S N b).card = ∑ i ∈ N ∪ shared S, degree S i := by
    simp only [degree,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp only [fixed,sum_boole,Nat.cast_id]
    congr 1
    ext i
    simp [and_comm]
  rw [eq,← sdiff_union_self_eq_union]
  rw [sum_union sdiff_disjoint]
  refine Nat.add_le_add_right ?_ _
  calc
    _ ≤ ∑ _i ∈ N \ shared S, 1 := by
      apply sum_le_sum
      intro i hi
      have h := (mem_sdiff.mp hi).2
      simp [shared] at h
      omega
    _ ≤ _ := by simpa using card_le_card (sdiff_subset (s:=N) (t:=shared S))


theorem shared_mono {S T : Finset (Finset I)} (h : S ⊆ T) : shared S ⊆ shared T := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans
    (card_le_card (filter_subset_filter _ h))⟩

theorem removable {B : Finset (Finset I)} {N : Finset I}
    (five : N.card = 5) (avoid : ∀ b ∈ B, ¬ N ⊆ b)
    (budget : ∀ S ⊆ B, S.Nonempty → Saturated B S → Budget S)
    {A : Finset (Finset I)} (hA : A ⊆ B) (hn : A.Nonempty) :
    ∃ b ∈ A, (fixed A N b).card ≤ 4 := by
  classical
  by_contra! h
  let F := B.powerset.filter (fun S => S.Nonempty ∧ ∀ b ∈ S, 5 ≤ (fixed S N b).card)
  have hF : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hA,hn,h⟩
  obtain ⟨S,hS,maxS⟩ := exists_max_image F card ⟨A,hF⟩
  obtain ⟨hs,hn,hd⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hs
  have sat : Saturated B S := by
    intro T ht st add
    have mt : T ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ht,hn.mono st,?_⟩
      intro b hb
      by_cases hbs : b ∈ S
      · exact (hd b hbs).trans (card_le_card
          (inter_subset_inter (Subset.refl _) (union_subset_union (Subset.refl _) (shared_mono st))))
      · exact (add b hb hbs).trans (card_le_card (inter_subset_inter (Subset.refl _) subset_union_right))
    rw [eq_of_subset_of_card_le st (maxS T mt)]
  have bound := budget_bound (budget S sub hn sat)
  have low : 5 * S.card ≤ ∑ b ∈ S, (fixed S N b).card := by
    simpa [mul_comm] using sum_le_sum hd
  have n := card_pos.mpr hn
  have := count S N
  obtain ⟨b,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have he : shared ({b} : Finset (Finset I)) = ∅ := by
    ext i
    have h1 : degree {b} i ≤ 1 := by
      simpa using card_le_card (filter_subset (i ∈ ·) ({b} : Finset (Finset I)))
    simp [shared,show ¬ 2 ≤ degree {b} i by omega]
  have h5 := hd b (mem_singleton_self _)
  rw [fixed,he,union_empty] at h5
  have eq := eq_of_subset_of_card_le (inter_subset_right (s₁:=b) (s₂:=N)) (five.le.trans h5)
  apply avoid b (sub (mem_singleton_self _))
  exact eq ▸ inter_subset_left


variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [Fintype I] [DecidableEq I] in
theorem interpolate (P : I → W) (S : Finset I)
    (li : LinearIndependent ℝ (fun i : S => P i)) (z : I → ℝ) :
    ∃ r : Dual ℝ W, ∀ i ∈ S, r (P i) = z i := by
  let U := Basis.span li
  obtain ⟨r,hr⟩ := (U.constr ℝ (fun i => z i)).exists_extend
  refine ⟨r,?_⟩
  intro i hi
  let j : S := ⟨i,hi⟩
  have h := LinearMap.congr_fun hr (U j)
  rw [U.constr_basis] at h
  simpa [U,Basis.span_apply,j] using h

/-- Realize prescribed values on the distinguished labels and impose
linearity on every body by induction. -/
theorem extend {B : Finset (Finset I)} {N : Finset I}
    (five : N.card = 5) (avoid : ∀ b ∈ B, ¬ N ⊆ b)
    (budget : ∀ S ⊆ B, S.Nonempty → Saturated B S → Budget S)
    (P : I → W) (gen : ∀ S : Finset I, S.card ≤ 4 → LinearIndependent ℝ (fun i : S => P i))
    (x : I → ℝ) (A : Finset (Finset I)) (sub : A ⊆ B) :
    ∃ z : I → ℝ, (∀ i ∈ N, z i = x i) ∧ ∀ b ∈ A, ∃ r : Dual ℝ W, ∀ i ∈ b, r (P i) = z i := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hem|hne
    · subst A
      exact ⟨x,fun _ _ => rfl,by simp⟩
    obtain ⟨b,hb,hfix⟩ := removable five avoid budget sub hne
    obtain ⟨z,hz,hA⟩ := ih (A.erase b) (erase_ssubset hb) ((erase_subset _ _).trans sub)
    obtain ⟨r,hr⟩ := interpolate P (fixed A N b) (gen _ hfix) z
    let y := fun i => if i ∈ b then r (P i) else z i
    have keep (i : I) (hi : i ∈ N ∪ shared A) : y i = z i := by
      unfold y
      split
      · exact hr i (mem_inter.mpr ⟨by assumption,hi⟩)
      · rfl
    refine ⟨y,fun i hi => (keep i (mem_union_left _ hi)).trans (hz i hi),?_⟩
    intro c hc
    by_cases h : c = b
    · subst c
      exact ⟨r,fun i hi => (if_pos hi).symm⟩
    obtain ⟨s,hs⟩ := hA c (mem_erase.mpr ⟨h,hc⟩)
    refine ⟨s,?_⟩
    intro i hi
    rw [hs i hi]
    by_cases hj : i ∈ b
    · have h1 : 1 < degree A i := one_lt_card.mpr
        ⟨c,mem_filter.mpr ⟨hc,hi⟩,b,mem_filter.mpr ⟨hb,hj⟩,h⟩
      exact (keep i (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h1⟩))).symm
    · exact (if_neg hj).symm


def bodySet (B : Finset (Finset I)) : Set (Set I) := {b | ∃ c ∈ B, b = ↑c}

theorem onto {ι : Type*} [Fintype ι] (N : ι → I) (inj : Function.Injective N)
    (five : Fintype.card ι = 5) {B : Finset (Finset I)}
    (avoid : ∀ b ∈ B, ¬ univ.image N ⊆ b)
    (budget : ∀ S ⊆ B, S.Nonempty → Saturated B S → Budget S)
    (P : I → W) (gen : ∀ S : Finset I, S.card ≤ 4 → LinearIndependent ℝ (fun i : S => P i)) :
    ∀ x : ι → ℝ, ∃ z ∈ Stress.lists P (bodySet B), ∀ i, z (N i) = x i := by
  intro x
  have card : (univ.image N).card = 5 := by rw [card_image_of_injective _ inj,card_univ,five]
  obtain ⟨z,hz,hb⟩ := extend card avoid budget P gen (Function.extend N x 0) B (Subset.refl B)
  refine ⟨z,?_,fun i => (hz _ (mem_image_of_mem N (mem_univ i))).trans (inj.extend_apply x 0 i)⟩
  rintro b ⟨c,hc,rfl⟩
  exact hb c hc

def covered (S : Finset (Finset I)) : Finset I := univ.filter (fun i => 0 < degree S i)

theorem double_count (S : Finset (Finset I)) :
    (∑ b ∈ S, b.card) + (shared S).card = (covered S).card + ∑ i ∈ shared S, degree S i := by
  have h : ∑ b ∈ S, b.card = ∑ i, degree S i := by
    simp only [degree,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp
  rw [h,shared,covered,card_filter,card_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

/-- A one-sided union rank formula suffices. The two excess terms are
the repeated edges counted globally and at each endpoint. -/
theorem of_rank {S : Finset (Finset I)} (hn : S.Nonempty)
    (rank hinges : ℕ) (p : I → ℕ)
    (lower : 3 * (∑ b ∈ S, b.card) ≤ rank + 6 * S.card + hinges)
    (upper : rank + 6 ≤ 3 * (covered S).card)
    (ends : 2 * hinges = ∑ i ∈ shared S, p i)
    (incident : ∀ i ∈ shared S, 2 * p i + 4 ≤ 3 * degree S i) : Budget S := by
  refine ⟨p,?_,incident⟩
  have := double_count S
  have hn' := card_pos.mpr hn
  omega

end Graver.Divisor.Variation

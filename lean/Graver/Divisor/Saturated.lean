import Graver.Divisor.Variation

/-! # Stresses of a saturated body family -/

namespace Graver.Divisor.Variation
open Finset Module Submodule Stress
noncomputable section

variable {I E W : Type*} [DecidableEq I] [Fintype I] [AddCommGroup W] [Module ℝ W]
  [Fintype E] [DecidableEq E]

def edges (e : E → I × I) (b : Finset I) : Finset E :=
  univ.filter (fun a => (e a).1 ∈ b ∧ (e a).2 ∈ b)

def space (e : E → I × I) (P : I → W) (U : Finset E) :
    Submodule ℝ (Dual ℝ (E → ℝ)) where
  carrier := {d | d ∈ (LinearMap.range (rates (K:=ℝ) e P)).dualAnnihilator ∧
    ∀ x y, (∀ a ∈ U, x a = y a) → d x = d y}
  zero_mem' := ⟨zero_mem _,fun _ _ _ => rfl⟩
  add_mem' := fun {_ _} hd hf => ⟨add_mem hd.1 hf.1,fun x y h =>
    by rw [LinearMap.add_apply,LinearMap.add_apply,hd.2 x y h,hf.2 x y h]⟩
  smul_mem' := fun _ _ hd => ⟨smul_mem _ _ hd.1,fun x y h =>
    by rw [LinearMap.smul_apply,LinearMap.smul_apply,hd.2 x y h]⟩

def localStress (e : E → I × I) (P : I → W) (b : Finset I) := space e P (edges e b)

omit [Fintype I] [DecidableEq E] in
theorem split_le (e : E → I × I) (P : I → W) {B : Finset (Finset I)}
    (hs : splits ℝ e P (bodySet B)) :
    (LinearMap.range (rates (K:=ℝ) e P)).dualAnnihilator ≤ ⨆ b ∈ B, localStress e P b := by
  refine hs.trans (span_le.mpr ?_)
  rintro d ⟨hd,b,⟨c,hc,rfl⟩,hn⟩
  apply (le_iSup₂ (f:=fun b (_ : b ∈ B) => localStress e P b) c hc)
  exact ⟨hd,fun x y h => hn x y (fun a hi hj => h a (mem_filter.mpr ⟨mem_univ _,hi,hj⟩))⟩

/-- Isolating an omitted term by changing only the entries on its
body shows that it is supported on that body's shared labels. -/
theorem omitted (e : E → I × I) (P : I → W) {S T : Finset (Finset I)}
    (sub : S ⊆ T) {b : Finset I} (hb : b ∈ T) (out : b ∉ S)
    (f : ∀ c, localStress e P c)
    (hd : (∑ c ∈ T, (f c).val) ∈ space e P (S.biUnion (edges e))) :
    (f b).val ∈ localStress e P (b ∩ shared T) := by
  refine ⟨(f b).property.1,?_⟩
  intro x y h
  let z := fun a => if a ∈ edges e b then x a else y a
  have equal (c : Finset I) (hc : c ∈ T) (ne : c ≠ b) (a : E) (ha : a ∈ edges e c) :
      z a = y a := by
    unfold z
    split
    · rename_i hl
      obtain ⟨hi,hj⟩ := (mem_filter.mp ha).2
      obtain ⟨hi',hj'⟩ := (mem_filter.mp hl).2
      have shared' (i : I) (u : i ∈ c) (v : i ∈ b) : i ∈ shared T := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        exact one_lt_card.mpr ⟨c,mem_filter.mpr ⟨hc,u⟩,b,mem_filter.mpr ⟨hb,v⟩,ne⟩
      exact h _ (mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨hi',shared' _ hi hi'⟩,
        mem_inter.mpr ⟨hj',shared' _ hj hj'⟩⟩)
    · rfl
  have hsum := hd.2 z y (by
    intro a ha
    obtain ⟨c,hc,hca⟩ := mem_biUnion.mp ha
    exact equal c (sub hc) (fun h => out (h ▸ hc)) a hca)
  rw [LinearMap.sum_apply,LinearMap.sum_apply,← sum_erase_add _ _ hb,← sum_erase_add _ _ hb] at hsum
  have hrest : ∑ c ∈ T.erase b, (f c).val z = ∑ c ∈ T.erase b, (f c).val y :=
    sum_congr rfl fun c hc => (f c).property.2 z y
      (equal c (mem_erase.mp hc).2 (mem_erase.mp hc).1)
  rw [hrest] at hsum
  exact ((f b).property.2 x z (fun a ha => (if_pos ha).symm)).trans (add_left_cancel hsum)


theorem saturated_le (e : E → I × I) (P : I → W) {B S : Finset (Finset I)}
    (hs : splits ℝ e P (bodySet B)) (sub : S ⊆ B) (sat : Saturated B S)
    (small : ∀ b : Finset I, b.card ≤ 4 → localStress e P b = ⊥) :
    space e P (S.biUnion (edges e)) ≤ ⨆ b ∈ S, localStress e P b := by
  classical
  intro d hd
  obtain ⟨f,hf⟩ := (mem_iSup_finset_iff_exists_sum (localStress e P) d).mp (split_le e P hs hd.1)
  let T := S ∪ B.filter (fun c => (f c).val ≠ 0)
  have st : S ⊆ T := subset_union_left
  have tb : T ⊆ B := union_subset sub (filter_subset _ _)
  have eq : ∑ c ∈ T, (f c).val = d := by
    refine (sum_subset tb ?_).trans hf
    intro c hc hn
    exact by_contra (fun ne => hn (mem_union_right _ (mem_filter.mpr ⟨hc,ne⟩)))
  have ts : T ⊆ S := by
    apply sat T tb st
    intro b hb ho
    by_contra! h
    have H := omitted e P st hb ho f (by rw [eq];exact hd)
    rw [small _ (Nat.le_of_lt_succ h),mem_bot] at H
    exact (mem_filter.mp ((mem_union.mp hb).resolve_left ho)).2 H
  rw [Subset.antisymm ts st] at eq
  exact (mem_iSup_finset_iff_exists_sum (localStress e P) d).mpr ⟨f,eq⟩

omit [Fintype I] [DecidableEq E] in
theorem sum_bound (e : E → I × I) (P : I → W) (S : Finset (Finset I)) :
    finrank ℝ (⨆ b ∈ S, localStress e P b : Submodule ℝ (Dual ℝ (E → ℝ))) ≤
      ∑ b ∈ S, finrank ℝ (localStress e P b) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S h ih =>
    rw [sum_insert h]
    rw [Finset.iSup_insert]
    have := Submodule.finrank_sup_add_finrank_inf_eq (localStress e P b)
      (⨆ c ∈ S, localStress e P c)
    omega

theorem union_budget (e : E → I × I) (P : I → W) {B S : Finset (Finset I)}
    (hs : splits ℝ e P (bodySet B)) (sub : S ⊆ B) (hn : S.Nonempty) (sat : Saturated B S)
    (small : ∀ b : Finset I, b.card ≤ 4 → localStress e P b = ⊥)
    (clique : ∀ b ∈ B, 3 * b.card + finrank ℝ (localStress e P b) ≤ 6 + (edges e b).card)
    (upper : (S.biUnion (edges e)).card + 6 ≤
      3 * (covered S).card + finrank ℝ (space e P (S.biUnion (edges e))))
    (p : I → ℕ)
    (ends : 2 * (∑ b ∈ S, (edges e b).card) =
      2 * (S.biUnion (edges e)).card + ∑ i ∈ shared S, p i)
    (incident : ∀ i ∈ shared S, 2 * p i + 4 ≤ 3 * degree S i) :
    Budget S := by
  have dim := (Submodule.finrank_mono (saturated_le e P hs sub sat small)).trans (sum_bound e P S)
  have hc := sum_le_sum (s:=S) (fun b hb => clique b (sub hb))
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hc
  have cnt := double_count S
  have pos := card_pos.mpr hn
  exact ⟨p,by omega,incident⟩


omit [Fintype I] [DecidableEq E] in
theorem independent_small {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E → I × I) (P : I → V)
    (inj : Function.Injective e) (oriented : ∀ a, (e a).swap ∉ Set.range e)
    (gen : ∀ S : Finset I, S.card ≤ 4 → LinearIndependent ℝ (fun i : S => P i))
    (b : Finset I) (hb : b.card ≤ 4) : localStress e P b = ⊥ := by
  classical
  apply bot_unique
  intro d hd
  rw [mem_bot]
  apply LinearMap.ext
  intro y
  let t := Function.extend e y (fun _ => (0:ℝ))
  choose u hu using fun i : I => interpolate P b (gen b hb) (fun j => t (i,j))
  have loop (i : I) : t (i,i) = 0 := by
    have h : (i,i) ∉ Set.range e := by
      rintro ⟨a,ha⟩
      exact oriented a ⟨a,by rw [ha];rfl⟩
    exact Function.extend_apply' _ _ _ h
  have eq : d y = d (rates e P u) := by
    apply hd.2
    intro a ha
    obtain ⟨hi,hj⟩ := (mem_filter.mp ha).2
    have back : t ((e a).2,(e a).1) = 0 := Function.extend_apply' _ _ _ (oriented a)
    have forward : t ((e a).1,(e a).2) = y a := inj.extend_apply _ _ _
    change y a = rate P u (e a).1 (e a).2
    simp only [rate,LinearMap.sub_apply,map_sub,hu _ _ hi,hu _ _ hj,loop,back,forward]
    ring
  exact eq.trans ((mem_dualAnnihilator _).mp hd.1 _ ⟨_,rfl⟩)


def multiplicity (e : E → I × I) (S : Finset (Finset I)) (a : E) : ℕ :=
  (S.filter (fun b => a ∈ edges e b)).card

def incidentExcess (e : E → I × I) (S : Finset (Finset I)) (i : I) : ℕ :=
  ∑ a, if i ∈ ({(e a).1,(e a).2} : Finset I) then multiplicity e S a - 1 else 0

omit [Fintype I] in
theorem edge_count (e : E → I × I) (S : Finset (Finset I)) :
    (∑ b ∈ S, (edges e b).card) =
      (S.biUnion (edges e)).card + ∑ a, (multiplicity e S a - 1) := by
  have h : ∑ b ∈ S, (edges e b).card = ∑ a, multiplicity e S a := by
    simp only [multiplicity,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp
  have eq : S.biUnion (edges e) = univ.filter (fun a => 0 < multiplicity e S a) := by
    ext a
    simp [multiplicity,card_pos,Finset.Nonempty]
  rw [h,eq,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  split <;> omega

theorem edge_ends (e : E → I × I) (oriented : ∀ a, (e a).swap ∉ Set.range e)
    (S : Finset (Finset I)) :
    2 * (∑ b ∈ S, (edges e b).card) =
      2 * (S.biUnion (edges e)).card + ∑ i ∈ shared S, incidentExcess e S i := by
  rw [edge_count,mul_add,mul_sum]
  congr 1
  unfold incidentExcess
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : 1 < multiplicity e S a
  · obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp h
    have hi : ({(e a).1,(e a).2} : Finset I) ⊆ shared S := by
      intro i hm
      have mem (d : Finset I) (hd : d ∈ S.filter (fun u => a ∈ edges e u)) :
          d ∈ S.filter (i ∈ ·) := by
        obtain ⟨hs,he⟩ := mem_filter.mp hd
        obtain ⟨h1,h2⟩ := (mem_filter.mp he).2
        refine mem_filter.mpr ⟨hs,?_⟩
        rcases mem_insert.mp hm with h|h
        · exact h.symm ▸ h1
        · exact (mem_singleton.mp h).symm ▸ h2
      exact mem_filter.mpr ⟨mem_univ _,one_lt_card.mpr ⟨b,mem b hb,c,mem c hc,ne⟩⟩
    have hn : (e a).1 ≠ (e a).2 := by
      intro eq
      exact oriented a ⟨a,Prod.ext eq eq.symm⟩
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,card_pair hn,smul_eq_mul]
  · have he : multiplicity e S a - 1 = 0 := by omega
    simp [he]

open Filter Topology
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem rank_from_bodies (e : E → I × I) (P : I → V)
    (l : Dual ℝ V) (hl : ∀ i, l (P i) = 1) {B : Finset (Finset I)}
    (hs : splits ℝ e P (bodySet B)) (u : I → Dual ℝ V)
    (N : ι → I) (M : V →ₗ[ℝ] Dual ℝ V) (base : Set E)
    (old : ∀ a ∈ base, rate P u (e a).1 (e a).2 = 0)
    (cover : ∀ i j, ¬ (M (P (N i)) (P (N j)) + M (P (N j)) (P (N i)) ≠ 0) → i ≠ j → ∃ a,
      e a = (N i,N j) ∨ e a = (N j,N i))
    (inj : Function.Injective e) (oriented : ∀ a, (e a).swap ∉ Set.range e)
    (gen : ∀ S : Finset I, S.card ≤ 4 → LinearIndependent ℝ (fun i : S => P i))
    (distinct : Function.Injective N) (avoid : ∀ b ∈ B, ¬ univ.image N ⊆ b)
    (clique : ∀ b ∈ B, 3 * b.card + finrank ℝ (localStress e P b) ≤ 6 + (edges e b).card)
    (upper : ∀ S ⊆ B, S.Nonempty → (S.biUnion (edges e)).card + 6 ≤
      3 * (covered S).card + finrank ℝ (space e P (S.biUnion (edges e))))
    (incident : ∀ S ⊆ B, ∀ i ∈ shared S, 2 * incidentExcess e S i + 4 ≤ 3 * degree S i)
    (interp : ∀ᶠ Q in 𝓝 P, (∀ i, l (Q i) = 1) →
      ∀ v : I → Dual ℝ V, (∀ k, v k (Q k) = 0) →
      (∀ a ∈ base, rate Q v (e a).1 (e a).2 = 0) →
      ∃ H : V →ₗ[ℝ] Dual ℝ V, ∀ i, H (Q (N i)) = v (N i))
    (diag : ∀ i, M (P (N i)) (P (N i)) = 0)
    (five : Fintype.card ι = 5)
    (no : NoTriangle (Matrix.of (fun i j => rate P u (N i) (N j))))
    (dim : finrank ℝ V < Fintype.card ι) :
    3 ≤ finrank ℝ (LinearMap.range (M + M.flip)) := by
  have budget : ∀ S ⊆ B, S.Nonempty → Saturated B S → Budget S :=
    fun S sub hn sat => union_budget e P hs sub hn sat (independent_small e P inj oriented gen)
      clique (upper S sub hn) (incidentExcess e S) (edge_ends e oriented S) (incident S sub)
  exact rank_from_stress e P l hl hs u N M base old cover
    (onto N distinct five avoid budget P gen) interp diag five.ge no dim

end
end Graver.Divisor.Variation

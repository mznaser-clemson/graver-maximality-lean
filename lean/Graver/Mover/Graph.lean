import Graver.Mover.Residual
import Graver.Frame.Loss

/-! # The retained pinned system at a pivot -/
noncomputable section
namespace Graver.Mover
open Matrix Module Submodule MvPolynomial Spokes Placement Bridge Isolated Complete Finset
open scoped Classical

variable {n : ℕ} {U T : Finset (Fin n)} {W : Family (Edge n)} {k l : Fin n}
attribute [local instance] Graver.Midpoint.charZero

def functional (n : ℕ) : Loads n ≃ₗ[FieldAt n] Velocity n where
  toFun w := { toFun := fun y => y ⬝ᵥ w
               map_add' := fun _ _ => add_dotProduct _ _ _
               map_smul' := by intro a y; simp [smul_dotProduct] }
  map_add' := by intro a b; apply LinearMap.ext; intro y; simp [dotProduct_add]
  map_smul' := by intro a b; apply LinearMap.ext; intro y; simp [dotProduct_smul]
  invFun f := fun j => f (Pi.single j 1)
  left_inv := by intro w; funext j; simp
  right_inv := by
    intro f
    apply LinearMap.ext
    intro w
    have e : (∑ s : Slot n, w s • (Pi.single s 1 : Loads n)) = w := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply]
    have eq := congrArg f e
    rw [map_sum] at eq
    simp only [map_smul,smul_eq_mul] at eq
    exact eq

abbrev pinsAt (U T : Finset (Fin n)) (W : Family (Edge n)) :=
  (pins (FieldAt n) U T ⊔ bars W).dualAnnihilator.comap (functional n).toLinearMap

theorem pinned_iff {w : Loads n} :
    w ∈ pinsAt U T W ↔
      (∀ i, i ∉ U ∨ i ∈ T → ∀ j, w (i,j) = 0) ∧
      (∀ e : Edge n, W e → loadRow e ⬝ᵥ w = 0) := by
  rw [mem_comap,mem_dualAnnihilator]
  constructor
  · intro h
    constructor
    · intro i hi j
      have eq := h _ (mem_sup_left (single_pin hi j))
      change Pi.single (i,j) 1 ⬝ᵥ w = 0 at eq
      simpa using eq
    · intro e he
      exact h _ (mem_sup_right (subset_span ⟨e,he,rfl⟩))
  · rintro ⟨a,b⟩
    have le : pins (FieldAt n) U T ⊔ bars W ≤ LinearMap.ker (functional n w) := by
      apply sup_le
      · apply span_le.mpr
        rintro _ ⟨⟨i,j⟩,hi,rfl⟩
        change Pi.single (i,j) 1 ⬝ᵥ w = 0
        simpa using a i hi j
      · apply span_le.mpr
        rintro _ ⟨e,he,rfl⟩
        exact b e he
    exact fun _ h => le h

theorem placement_generic (n : ℕ) :
    AlgebraicIndependent ℚ (Zero.generic (n:=n)) := by
  have eq : (aeval (Zero.generic (n:=n)) :
      Graver.Poly n →ₐ[ℚ] FieldAt n).toRingHom =
      algebraMap (Graver.Poly n) (FieldAt n) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
      exact IsScalarTower.algebraMap_apply ℚ (Graver.Poly n) (FieldAt n) r
    · intro i
      simp [Zero.generic,pos]
  change Function.Injective (aeval (Zero.generic (n:=n)) :
      Graver.Poly n →ₐ[ℚ] FieldAt n).toRingHom
  rw [eq]
  exact IsFractionRing.injective _ _

theorem pinned_dimension (sub : T ⊆ U) (size : 3 ≤ T.card) (clique : incl (onSet T) W)
    (edges : incl W (onSet U)) :
    finrank (FieldAt n) (pinsAt U T W) = finrank (FieldAt n) (Motions W (onSet U)) := by
  have eq := ((functional n).submoduleMap (pinsAt U T W)).finrank_eq
  rw [pinsAt,map_comap_eq_of_surjective (show Function.Surjective
    (functional n).toLinearMap from (functional n).surjective)] at eq
  rw [pinsAt,eq]
  have a := pinned_dim (placement_generic n) sub size clique edges
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (pins (FieldAt n) U T ⊔ bars W)
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at b
  change finrank (FieldAt n) ↥(pins (FieldAt n) U T ⊔ bars W) + _ = _ at a
  exact Nat.add_left_cancel (b.trans a.symm)

section Fresh
variable (x : Fin (n+1))

theorem retained_pos (m : Fin (n+1)) (ne : m ≠ x) (i : Fin 3) :
    ∃ a, renameField x a = pos m i := by
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq ne
  exact ⟨_,rename_pos x v i⟩

theorem relative (m : Fin (n+1)) (ne : m ≠ x) :
    ∃ f : Poly (FieldAt n) →+* FieldAt (n+1), Function.Injective f ∧
    (∀ a, f (C a) = renameField x a) ∧ (∀ i, f (X i) = pos x i - pos m i) := by
  choose a ha using retained_pos x m ne
  letI := (renameField x).toAlgebra
  let F := (aeval (pos x) : Poly (FieldAt n) →ₐ[FieldAt n] FieldAt (n+1)).toRingHom
  have inj : Function.Injective F := Generic.independent x
  let g : Poly (FieldAt n) →+* Poly (FieldAt n) :=
    eval₂Hom C (fun i => X i - C (a i))
  let h : Poly (FieldAt n) →+* Poly (FieldAt n) :=
    eval₂Hom C (fun i => X i + C (a i))
  have eq : h.comp g = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [g,h]
    · intro i; simp [g,h]
  have ig : Function.Injective g := Function.LeftInverse.injective
    (show Function.LeftInverse h g from fun y => DFunLike.congr_fun eq y)
  have base (r : FieldAt n) : F (C r) = renameField x r := by
    simp only [F,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
    rfl
  refine ⟨F.comp g,inj.comp ig,fun r => ?_,fun i => ?_⟩
  · simp [g,base]
  · simp [g,base,ha]
    simp [F]

theorem old_bar {e : Edge (n+1)} (off : ¬ touches e x) (j : Slot (n+1)) :
    ∃ a, renameField x a = loadRow e j := by
  obtain ⟨a,ha⟩ := retained_pos x e.val.1 (fun h => off (.inl h)) j.2
  obtain ⟨b,hb⟩ := retained_pos x e.val.2 (fun h => off (.inr h)) j.2
  refine ⟨if j.1 = e.val.1 then a-b else if j.1 = e.val.2 then -(a-b) else 0,?_⟩
  simp only [loadRow,Zero.row,bar,Zero.direction,Bool.false_eq_true,ite_false,diff]
  split_ifs <;> simp [ha,hb]

theorem old_kernel {S Y : Finset (Fin (n+1))} {A : Family (Edge (n+1))}
    (off : incl A (oldPairs x))
    {f : Poly (FieldAt n) →+* FieldAt (n+1)} (keeps : ∀ a, f (C a) = renameField x a) :
    Old f (pinsAt S Y A) := by
  intro p hp w hw
  obtain ⟨pin,edge⟩ := pinned_iff.mp hw
  apply pinned_iff.mpr
  refine ⟨fun i hi j => ?_,fun e he => ?_⟩
  · simp [pin i hi j]
  · choose a ha using old_bar x (away.mp (off e he))
    have eq : ∑ j, a j * p (w j) = 0 := by
      have h := congrArg p (edge e he)
      simp only [dotProduct,map_sum,map_zero] at h
      simp only [← ha,← keeps,hp] at h
      exact h
    simp only [dotProduct,← ha,← keeps,← map_mul,← map_sum,eq,map_zero]

end Fresh

structure Site (W : Family (Edge n)) (T : Finset (Fin n)) (i k l : Fin n) (s : FieldAt n) : Prop where
  ki : k ≠ i
  li : l ≠ i
  lk : l ≠ k
  old : incl W (oldPairs i)
  clique : incl (onSet T) W
  inside : T ⊆ Stack.remain i k
  size : 3 ≤ T.card
  two : finrank (FieldAt n) (Motions W (oldPairs i)) = 2
  covers : ∀ y : Triple (FieldAt n), (∑ j, (pos k j - pos l j) * y j) = 0 →
    ∃ u ∈ velocities W, (∀ v ∈ T, component u v = 0) ∧
      component u k = s • y ∧ component u l = y

abbrev kept (W : Family (Edge n)) (T : Finset (Fin n)) (i k : Fin n) :=
  pinsAt (Stack.remain i k) T (without W k)

namespace Site
variable {i : Fin n} {s : FieldAt n} (H : Site W T i k l s)
include H

theorem counts : finrank (FieldAt n) (kept W T i k) + spatial n (without W k) + 3 =
    2 + spatial n W := by
  have w : incl (without W k) (onSet (Stack.remain i k)) := by
    intro e he
    have a := away.mp (H.old e he.1)
    exact ⟨(Stack.rest_iff _).mpr ⟨fun h => a (.inl h),fun h => he.2 (.inl h)⟩,
      (Stack.rest_iff _).mpr ⟨fun h => a (.inr h),fun h => he.2 (.inr h)⟩⟩
  have c : incl (onSet T) (without W k) := by
    intro e he
    exact ⟨H.clique e he,fun h => ((Stack.rest_iff _).mp (H.inside (Complete.inside he h))).2 rfl⟩
  have b := H.size.trans (card_le_card H.inside)
  have eq : (Stack.remain i k).card + 1 = (univ.erase i).card :=
    card_erase_add_one (by simp [H.ki])
  rw [kept,pinned_dimension H.inside H.size c w,dimension w,← H.two,dimension H.old]
  rw [oldPairs,Complete.formula (spatial_rules n),Complete.formula (spatial_rules n),
    if_neg (by omega),if_neg (by omega)]
  omega

theorem restrict {u : Velocity n} (hu : u ∈ velocities W)
    (pin : ∀ v ∈ T, component u v = 0) :
    ∃ w ∈ kept W T i k, ∀ v ∈ Stack.remain i k, ∀ j, w (v,j) = component u v j := by
  let a := Stack.remain i k
  let w : Loads n := fun x => if x.1 ∈ a then component u x.1 x.2 else 0
  refine ⟨w,pinned_iff.mpr ⟨?_,?_⟩,fun v hv j => by simp [w,a,hv]⟩
  · intro v hv j
    rcases hv with hv|hv
    · simp [w,a,hv]
    · simp [w,pin v hv]
  · intro e he
    have old := away.mp (H.old e he.1)
    have eq : loadRow e ⬝ᵥ w = loadRow e ⬝ᵥ (functional n).symm u := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.1 ∈ a
      · simp only [w,if_pos ht]
        rfl
      have ne₁ : t.1 ≠ e.val.1 := by
        intro eq
        exact ht ((Stack.rest_iff _).mpr
          ⟨fun h => old (.inl (eq.symm.trans h)),fun h => he.2 (.inl (eq.symm.trans h))⟩)
      have ne₂ : t.1 ≠ e.val.2 := by
        intro eq
        exact ht ((Stack.rest_iff _).mpr
          ⟨fun h => old (.inr (eq.symm.trans h)),fun h => he.2 (.inr (eq.symm.trans h))⟩)
      simp [loadRow,Zero.row,bar,ne₁,ne₂]
    rw [eq]
    change (functional n) ((functional n).symm u) (loadRow e) = _
    rw [LinearEquiv.apply_symm_apply]
    exact Stack.killEdge hu he.1

end Site

section Param
variable {A : Family (Edge (n+1))} {Y : Finset (Fin (n+1))} {i k l : Fin (n+1)}
    {s : FieldAt (n+1)} (H : Site A Y i k l s)
include H

theorem site_plane {f : Poly (FieldAt n) →+* FieldAt (n+1)}
    (position : ∀ j, f (X j) = pos k j - pos l j) :
    Mover.Plane f (kept A Y i k) (fun j => (l,j)) := by
  intro y hy
  simp only [position] at hy
  obtain ⟨u,h,pin,_,mate⟩ := H.covers y hy
  obtain ⟨w,hw,r⟩ := H.restrict h pin
  refine ⟨⟨w,hw⟩,funext fun j => ?_⟩
  exact (r l ((Stack.rest_iff _).mpr ⟨H.li,H.lk⟩) j).trans (congrFun mate j)

theorem loss_four : spatial (n+1) (without A k) + 4 ≤ spatial (n+1) A := by
  obtain ⟨f,inj,base,fresh⟩ := relative k l H.lk
  have old : Old f (kept A Y i k) :=
    old_kernel k (fun _ h => away.mpr h.2) base
  have a := residual_dimension inj old (site_plane H fresh)
  have b := H.counts
  rw [← a] at b
  omega

end Param

end Graver.Mover

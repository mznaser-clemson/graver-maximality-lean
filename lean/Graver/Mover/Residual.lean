import Graver.Mover.FourBars
import Graver.Bridge.GraphClassification
import Graver.Bridge.PinRank

/-! # Extracting the three mate coordinates from transverse velocities

An arbitrary linear retraction onto the retained polynomial ring lets us
extract a coefficient of a fresh variable. On a pinned kernel defined
over the retained field this extraction preserves every old row.
-/
noncomputable section
namespace Graver.Mover
open MvPolynomial Matrix Module
variable {K L I : Type} [Field K] [Field L] [Fintype I]
variable {f : Poly K →+* L}

def Old (f : Poly K →+* L) (V : Submodule L (I → L)) :=
  ∀ p : L →+ K, (∀ a x, p (f (C a) * x) = a * p x) →
    ∀ w ∈ V, (fun i => f (C (p (w i)))) ∈ V

omit [Fintype I] in
theorem extraction (inj : Function.Injective f) (m : Fin 3 →₀ ℕ) :
    ∃ p : L →+ K, (∀ a x, p (f (C a) * x) = a * p x) ∧
      ∀ q : Poly K, p (f q) = coeff m q := by
  letI : Algebra K L := (f.comp C).toAlgebra
  let F : Poly K →ₗ[K] L :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by intro a x; rw [smul_eq_C_mul,map_mul];rfl }
  obtain ⟨R,hR⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let g := (lcoeff K m).comp R
  refine ⟨g.toAddMonoidHom,fun a x => g.map_smul a x,?_⟩
  intro q
  have e : R (f q) = q := LinearMap.congr_fun hR q
  change coeff m (R (f q)) = _
  rw [e]

variable {V : Submodule L (I → L)} {l : Fin 3 → I}

def projected (V : Submodule L (I → L)) (l : Fin 3 → I) : V →ₗ[L] Triple L :=
  LinearMap.pi fun i => (LinearMap.proj (l i)).comp V.subtype

def Plane (f : Poly K →+* L) (V : Submodule L (I → L)) (l : Fin 3 → I) :=
  ∀ y : Triple L, (∑ i, f (X i) * y i) = 0 → ∃ w : V, projected V l w = y

omit [Fintype I] in
theorem unit_mate (inj : Function.Injective f) (old : Old f V) (plane : Plane f V l)
    (j : Fin 3) :
    ∃ u : I → K, (fun a => f (C (u a))) ∈ V ∧ ∀ i, u (l i) = if i = j then 1 else 0 := by
  obtain ⟨k,ne⟩ := exists_ne j
  let y := fun i => (if i = j then f (X k) else 0) - (if i = k then f (X j) else 0)
  have test : (∑ i, f (X i) * y i) = 0 := by
    simp [y,mul_sub,mul_ite,Finset.sum_sub_distrib,mul_comm]
  obtain ⟨w,h⟩ := plane y test
  obtain ⟨p,lin,hp⟩ := extraction inj (Finsupp.single k 1)
  refine ⟨fun a => p (w.val a),old p lin _ w.property,?_⟩
  intro i
  have he : w.val (l i) = y i := congrFun h i
  simp only [he]
  by_cases e : i = j
  · subst i; simp [y,ne.symm,hp]
  by_cases g : i = k
  · subst i; simp [y,e,hp,coeff_X',Finsupp.single_left_inj,ne.symm]
  simp [y,e,g]

omit [Fintype I] in
theorem mate_onto (inj : Function.Injective f) (old : Old f V) (plane : Plane f V l) :
    Function.Surjective (projected V l) := by
  choose u hu eu using unit_mate inj old plane
  intro y
  refine ⟨∑ j, y j • (⟨_,hu j⟩ : V),?_⟩
  funext i
  change (∑ j, y j • (⟨_,hu j⟩ : V)).val (l i) = y i
  simp [Submodule.coe_sum,Finset.sum_apply,eu,apply_ite f]

theorem residual_dimension (inj : Function.Injective f) (old : Old f V) (plane : Plane f V l) :
    3 + finrank L (LinearMap.ker (projected V l)) = finrank L V := by
  have h := (projected V l).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (mate_onto inj old plane),finrank_top,finrank_pi,
    Fintype.card_fin] at h
  exact h

set_option maxHeartbeats 800000 in
theorem residual_vector (inj : Function.Injective f) (old : Old f V)
    (plane : Plane f V l) (bound : finrank L V ≤ 4) :
    ∃ a : I → K, (fun i => f (C (a i))) ∈ V ∧ (∀ j, a (l j) = 0) ∧
      ∀ w : V, projected V l w = 0 → ∃ t : L, ∀ i, w.val i = f (C (a i)) * t := by
  by_cases zero : ∀ w : V, projected V l w = 0 → w = 0
  · refine ⟨fun _ => 0,by simp; exact V.zero_mem,fun _ => rfl,?_⟩
    intro w hw
    exact ⟨0,by simp [zero w hw]⟩
  push_neg at zero
  obtain ⟨w,h,nw⟩ := zero
  obtain ⟨i,hi⟩ : ∃ i, w.val i ≠ 0 := by
    apply Classical.byContradiction
    intro none
    apply nw
    apply Subtype.ext
    funext j
    exact Classical.byContradiction fun ne => none ⟨j,ne⟩
  obtain ⟨p,lin,hp⟩ := extraction inj 0
  let v := (w.val i)⁻¹ • w
  let a := fun j => p (v.val j)
  have ha : (fun j => f (C (a j))) ∈ V := old p lin _ v.property
  have ai : a i = 1 := by
    have p1 := hp 1
    simp at p1
    simp [a,v,hi,p1]
  have az (j) : a (l j) = 0 := by
    have hz : w.val (l j) = 0 := congrFun h j
    simp [a,v,hz]
  refine ⟨a,ha,az,?_⟩
  let b : V := ⟨_,ha⟩
  have hb : projected V l b = 0 := by
    funext j
    change f (C (a (l j))) = 0
    simp [az]
  let c : LinearMap.ker (projected V l) := ⟨b,hb⟩
  have nc : c ≠ 0 := by
    intro eq
    have e : f (C (a i)) = 0 := congrFun (congrArg Subtype.val (congrArg Subtype.val eq)) i
    simp [ai] at e
  haveI : Nontrivial (LinearMap.ker (projected V l)) := ⟨⟨c,0,nc⟩⟩
  have size := residual_dimension inj old plane
  have pos : 0 < finrank L (LinearMap.ker (projected V l)) := (finrank_pos_iff (R:=L) (M:=↥(LinearMap.ker (projected V l)))).mpr inferInstance
  have one : finrank L (LinearMap.ker (projected V l)) = 1 := by omega
  intro x hx
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' (K:=L) c nc).mp one ⟨x,hx⟩
  refine ⟨t,fun j => ?_⟩
  rw [mul_comm]
  exact (congrFun (congrArg Subtype.val (congrArg Subtype.val ht)) j).symm

theorem coordinates (inj : Function.Injective f) (old : Old f V)
    (plane : Plane f V l) (bound : finrank L V ≤ 4) :
    ∃ (u : Fin 3 → I → K) (a : I → K),
      (∀ j, (fun i => f (C (u j i))) ∈ V) ∧ (fun i => f (C (a i))) ∈ V ∧
      (∀ i j, u j (l i) = if i = j then 1 else 0) ∧ (∀ j, a (l j) = 0) ∧
      ∀ w : V, ∃ t : L, ∀ i, w.val i =
        (∑ j, f (C (u j i)) * w.val (l j)) + f (C (a i)) * t := by
  choose u hu eu using unit_mate inj old plane
  obtain ⟨a,ha,ea,proj⟩ := residual_vector inj old plane bound
  refine ⟨u,a,hu,ha,fun i j => eu j i,ea,?_⟩
  intro w
  let x : V := ∑ j, w.val (l j) • (⟨_,hu j⟩ : V)
  have val (i : I) : x.val i = ∑ j, f (C (u j i)) * w.val (l j) := by
    simp [x,Submodule.coe_sum,Finset.sum_apply,mul_comm]
  have eq : projected V l (w-x) = 0 := by
    funext i
    change w.val (l i) - x.val (l i) = 0
    simp [val,eu,apply_ite f]
  obtain ⟨t,ht⟩ := proj _ eq
  refine ⟨t,fun i => ?_⟩
  rw [← val,← ht]
  change w.val i = x.val i + (w.val i - x.val i)
  abel

end Graver.Mover

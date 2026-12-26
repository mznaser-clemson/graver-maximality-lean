import Graver.Low
import Graver.Spatial.Classification
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The graph coordinates give the old projective frame for five-spoke
classification. The fresh coordinates are independent over the field
obtained by deleting their label. -/
noncomputable section
namespace Graver.Generic
open Spatial Isolated MvPolynomial
abbrev Axis := Spatial.Frame.Axis
abbrev V (n : ℕ) := Axis → FieldAt n

variable {n : ℕ}

def axes (n : ℕ) : Basis Axis (FieldAt n) (Rate (FieldAt n) (V n)) :=
  (Pi.basisFun (FieldAt n) Axis).dualBasis

def P (a : Fin n) : Rate (FieldAt n) (V n) :=
  Frame.point (axes n) (pos a)

theorem P_apply (a : Fin n) (y : V n) :
    P a y = y none + ∑ j, pos a j * y (some j) := by
  simp [P,Frame.point,axes,LinearMap.sum_apply,LinearMap.smul_apply]


/-- Flatten a polynomial in the three fresh variables whose coefficients
are polynomials in all the old slots. -/
private def merge (v : Fin (n+1)) : MvPolynomial (Fin 3) (Poly n) →+* Poly (n+1) :=
  eval₂Hom (rename (keepSlot v)).toRingHom (fun i => X (v,i))

private theorem merge_injective (v : Fin (n+1)) : Function.Injective (merge v) := by
  let Y := MvPolynomial (Fin 3) (Poly n)
  let z (s : Slot (n+1)) : Y :=
    v.insertNth (α := fun _ => Y) (X s.2) (fun i => C (X (i,s.2))) s.1
  let g : Poly (n+1) →+* Y := eval₂Hom (C.comp C) z
  have old : g.comp (rename (keepSlot v) : Poly n →ₐ[ℚ] Poly (n+1)).toRingHom = C := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [g]; rfl
    · intro i; simp [g,z,keepSlot]; rfl
  have h : g.comp (merge v) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,merge,eval₂Hom_C,RingHom.id_apply]
      exact DFunLike.congr_fun old r
    · intro i; simp [g,merge,z]; rfl
  exact Function.LeftInverse.injective (show Function.LeftInverse g (merge v)
    from fun y => DFunLike.congr_fun h y)

private theorem embed_injective (m : ℕ) :
    Function.Injective (algebraMap (Poly m) (FieldAt m)) :=
  IsFractionRing.injective (Poly m) (FieldAt m)

private theorem merge_embed_injective (v : Fin (n+1)) :
    Function.Injective ((algebraMap (Poly (n+1)) (FieldAt (n+1))).comp (merge v)) := by
  intro p q h
  exact merge_injective v (embed_injective (n+1) h)

set_option maxHeartbeats 800000 in
/-- The graph's three coordinates at v remain independent over the
entire rational function field of the retained labels. -/
theorem independent (v : Fin (n+1)) :
    letI := (renameField v).toAlgebra
    AlgebraicIndependent (FieldAt n) (pos v) := by
  letI := (renameField v).toAlgebra
  letI := ((renameField v).comp (algebraMap (Poly n) (FieldAt n))).toAlgebra
  letI : IsScalarTower (Poly n) (FieldAt n) (FieldAt (n+1)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.IsAlgebraic (Poly n) (FieldAt n) :=
    IsLocalization.isAlgebraic (FieldAt n) (nonZeroDivisors (Poly n))
  apply AlgebraicIndependent.extendScalars (FieldAt n) (R := Poly n)
  have eq : (aeval (pos v) : MvPolynomial (Fin 3) (Poly n) →ₐ[Poly n] FieldAt (n+1)).toRingHom =
      (algebraMap (Poly (n+1)) (FieldAt (n+1))).comp (merge v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,
        RingHom.comp_apply,merge,eval₂Hom_C]
      change renameField v (algebraMap (Poly n) (FieldAt n) r) = _
      unfold renameField IsFractionRing.map
      rw [IsLocalization.map_eq]
      rfl
    · intro i
      simp [merge,pos]
  change Function.Injective
    (aeval (pos v) : MvPolynomial (Fin 3) (Poly n) →ₐ[Poly n] FieldAt (n+1)).toRingHom
  rw [eq]
  exact merge_embed_injective v


/-- The actual homogeneous coordinate row. -/
def row (a : Fin n) : Axis → FieldAt n
  | none => 1
  | some j => pos a j

theorem coord_P (a : Fin n) (j : Axis) :
    (axes n).coord j (P a) = row a j := by
  cases j with
  | none => simp [P,Frame.point,row]
  | some j => simp [P,Frame.point,row,Finsupp.single_apply]

private def polyRows (u : Axis → Fin n) : Matrix Axis Axis (Poly n) :=
  Matrix.of fun i j => match j with
    | none => 1
    | some k => X (u i,k)

private def test (u : Axis → Fin n) (s : Slot n) : ℚ :=
  if s.1 = u (some s.2) then 1 else 0

private theorem detTest (u : Axis → Fin n) (hu : Function.Injective u) :
    (eval (test u)) (polyRows u).det ≠ 0 := by
  rw [RingHom.map_det]
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  let A := (eval (test u)).mapMatrix (polyRows u)
  have base (x : Axis → ℚ) : A.mulVec x none = x none := by
    simp [A,Matrix.mulVec,dotProduct,Fintype.sum_option,polyRows,test,hu.eq_iff]
  have step (x : Axis → ℚ) (j : Fin 3) : A.mulVec x (some j) = x none + x (some j) := by
    simp [A,Matrix.mulVec,dotProduct,Fintype.sum_option,polyRows,test,hu.eq_iff]
  intro x y eq
  have hx := congrFun eq none
  rw [base,base] at hx
  funext i
  cases i with
  | none => exact hx
  | some j =>
    have hj := congrFun eq (some j)
    rw [step,step,hx] at hj
    exact add_left_cancel hj

theorem fourIndependent (u : Axis → Fin n) (hu : Function.Injective u) :
    LinearIndependent (FieldAt n) (fun i => P (u i)) := by
  let φ := algebraMap (Poly n) (FieldAt n)
  have unit : IsUnit (φ.mapMatrix (polyRows u)) := by
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero]
    intro hz
    have h := IsFractionRing.injective (Poly n) (FieldAt n) (hz.trans (map_zero φ).symm)
    exact detTest u hu ((congrArg (eval (test u)) h).trans (map_zero _))
  apply LinearIndependent.of_comp (axes n).equivFun.toLinearMap
  have eq : (axes n).equivFun.toLinearMap ∘ (fun i => P (u i)) =
      (φ.mapMatrix (polyRows u)).row := by
    funext i j
    change (axes n).coord j (P (u i)) = _
    rw [coord_P]
    cases j <;> simp [φ,polyRows,row,pos]
  rw [eq]
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr unit


/-- Any four different labels give a basis in augmented coordinates. -/
theorem fourBasis {J : Type} [Fintype J] (card : Fintype.card J = 4)
    (u : J → Fin n) (hu : Function.Injective u) :
    ∃ b : Basis J (FieldAt n) (Rate (FieldAt n) (V n)), ∀ i, b i = P (u i) := by
  classical
  let e : Axis ≃ J := Fintype.equivOfCardEq (by simp [card,Axis,Frame.Axis])
  have li : LinearIndependent (FieldAt n) (fun i => P (u i)) := by
    have h := (fourIndependent (u ∘ e) (hu.comp e.injective)).comp e.symm e.symm.injective
    simpa [Function.comp_def] using h
  have dim : Fintype.card J = Module.finrank (FieldAt n) (Rate (FieldAt n) (V n)) := by
    rw [Module.finrank_eq_card_basis (axes n)]
    simp [Axis,Frame.Axis,card]
  letI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let b := Basis.mk li (li.span_eq_top_of_card_eq_finrank dim).ge
  exact ⟨b, fun i => by simp [b]⟩

section Five
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem basisOff (size : Fintype.card I = 5) (u : I → Fin n) (hu : Function.Injective u)
    (k : I) : ∃ b : Basis {i : I // i ≠ k} (FieldAt n) (Rate (FieldAt n) (V n)),
      ∀ i, b i = P (u i.val) := by
  apply fourBasis _ (fun i : {i : I // i ≠ k} => u i.val)
    (hu.comp Subtype.val_injective)
  rw [Fintype.card_subtype_compl (fun i => i = k),size]
  simp

private theorem allNonzero (size : Fintype.card I = 5) (u : I → Fin n)
    (hu : Function.Injective u) (z : I → FieldAt n) (nz : z ≠ 0)
    (hz : ∑ i, z i • P (u i) = 0) (k : I) : z k ≠ 0 := by
  intro zk
  obtain ⟨b,hb⟩ := basisOff size u hu k
  have off : ∑ i : {i : I // i ≠ k}, z i.val • b i = 0 := by
    simp_rw [hb]
    rw [← Finset.sum_subtype (Finset.univ.erase k) (fun i => by simp)
      (fun i => z i • P (u i))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),zk,zero_smul,zero_add] at hz
    exact hz
  have h := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => z i.val) off
  apply nz
  funext i
  by_cases ik : i = k
  · exact ik.symm ▸ zk
  · exact h ⟨i,ik⟩

end Five


section Build

variable {I : Type} [Fintype I]

/-- Five columns of height four have a dependence over the old field. -/
private theorem dependence (size : Fintype.card I = 5) (r : I → Axis → FieldAt n) :
    ∃ d : I → FieldAt n, d ≠ 0 ∧ ∑ i, d i • r i = 0 := by
  let T : (I → FieldAt n) →ₗ[FieldAt n] (Axis → FieldAt n) := {
    toFun := fun x => ∑ i, x i • r i
    map_add' := by
      intro x y
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      simp [Finset.smul_sum,mul_smul]
  }
  have ne : LinearMap.ker T ≠ ⊥ := by
    intro he
    have bound := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    simp [Module.finrank_pi,Axis,Frame.Axis,size] at bound
  obtain ⟨d,hd,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨d,nz,hd⟩

variable (v : Fin (n+1))

omit [Fintype I] in
/-- Retained labels have coordinates over the deleted graph's field. -/
theorem oldRows (u : I → Fin (n+1)) (off : ∀ i, u i ≠ v) :
    ∃ r : I → Axis → FieldAt n, ∀ i j,
      renameField v (r i j) = (axes (n+1)).coord j (P (u i)) := by
  choose t ht using fun i => Fin.exists_succAbove_eq (off i)
  refine ⟨fun i => row (t i),fun i j => ?_⟩
  rw [coord_P]
  cases j <;> simp [row,rename_pos,ht]

private theorem transport {m : ℕ} (φ : FieldAt n →+* FieldAt m)
    (u : I → Fin m) (r : I → Axis → FieldAt n)
    (hr : ∀ i j, φ (r i j) = (axes m).coord j (P (u i)))
    (d : I → FieldAt n) (hd : ∑ i, d i • r i = 0) :
    ∑ i, φ (d i) • P (u i) = 0 := by
  apply (axes m).repr.injective
  ext j
  change (axes m).coord j _ = (axes m).coord j 0
  have h := congrArg φ (congrFun hd j)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,
    map_zero,hr] at h
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using h

theorem frame (size : Fintype.card I = 5) (u : I → Fin (n+1)) (hu : Function.Injective u)
    (off : ∀ i, u i ≠ v) :
    ∃ (p : Frame I (FieldAt (n+1)) (V (n+1))) (r : I → Axis → FieldAt n) (d : I → FieldAt n),
      (∀ i, p.P i = P (u i)) ∧
      (∀ i j, renameField v (r i j) = (axes (n+1)).coord j (p.P i)) ∧
      (∀ i, renameField v (d i) = p.δ i) := by
  classical
  obtain ⟨r,hr⟩ := oldRows v u off
  obtain ⟨d,nd,hd⟩ := dependence size r
  let z := fun i => renameField v (d i)
  have hz := transport (renameField v) u r hr d hd
  have nz : z ≠ 0 := by
    intro eq
    apply nd
    funext i
    apply (renameField v).injective
    exact (congrFun eq i).trans (map_zero _).symm
  let p : Frame I (FieldAt (n+1)) (V (n+1)) := {
    size := size
    P := fun i => P (u i)
    δ := z
    nz := allNonzero size u hu z nz hz
    dep := hz
    gen := basisOff size u hu
  }
  exact ⟨p,r,d,fun _ => rfl,hr,fun _ => rfl⟩

end Build

theorem data {B : Spokes.Family (Edge (n+1))} {v : Fin (n+1)} (low : valence B v = 5) :
    ∃ (p : Frame ↥(neighbors B v) (FieldAt (n+1)) (V (n+1)))
      (r : ↥(neighbors B v) → Axis → FieldAt n) (d : ↥(neighbors B v) → FieldAt n),
      (∀ i, p.P i = P i.val) ∧
      (∀ i j, renameField v (r i j) = (axes (n+1)).coord j (p.P i)) ∧
      (∀ i, renameField v (d i) = p.δ i) := by
  apply frame v _ (fun i : ↥(neighbors B v) => i.val) Subtype.val_injective
  · exact fun i e => off_neighbors (e ▸ i.property)
  · simpa [card_neighbors] using low



end Graver.Generic

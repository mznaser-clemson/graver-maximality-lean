import Graver.Bridge.Field
import Graver.Bridge.AllMotions

/-! The interpolation condition is locally persistent at a generic real
placement. We first express the interpolation and its discrepancy as a
finite system of linear identities over the rational function field. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset MvPolynomial Filter Topology
open Graver.Placement Graver.Bridge
open scoped Classical
variable {n : ℕ}

section Certificate
variable {I L A H K : Type} [Fintype L] [Fintype A] [Fintype H] [Field K]

/-- Each velocity annihilating the old loads has an interpolation in
the columns X. We can choose the coefficients linearly in that velocity.
This gives a certificate with one row of correction terms per label. -/
private theorem certificate
    (D : I → L → K) (X : I → A → K) (R : H → L → K)
    (existsFit : ∀ u : Dual K (L → K), (∀ e, u (R e) = 0) →
      ∃ t : A → K, ∀ j, u (D j) = ∑ a, X j a * t a) :
    ∃ (c : A → L → K) (r : I → H → K),
      ∀ j s, D j s = (∑ a, X j a * c a s) + ∑ e, R e s * r j e := by
  let N := Submodule.span K (Set.range R)
  let q := N.mkQ
  let b := Module.finBasis K ((L → K) ⧸ N)
  let f := fun i => (b.coord i).comp q
  have annihilate (i) (e) : f i (R e) = 0 := by
    have h : q (R e) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [show q = N.mkQ from rfl,N.ker_mkQ]
      exact Submodule.subset_span ⟨e,rfl⟩
    exact (congrArg (b.coord i) h).trans (map_zero _)
  choose t ht using fun i => existsFit (f i) (annihilate i)
  choose v hv using fun a => N.mkQ_surjective (∑ i, t i a • b i)
  have act (i) (a : A) : f i (v a) = t i a := by
    unfold f q
    rw [LinearMap.comp_apply,hv,map_sum]
    simp [Finsupp.single_apply]
  have residual (j : I) : D j - ∑ a, X j a • v a ∈ N := by
    rw [← N.ker_mkQ,LinearMap.mem_ker]
    apply b.repr.injective
    ext i
    change f i (D j - ∑ a, X j a • v a) = b.coord i 0
    rw [map_sub,map_sum,map_zero,ht]
    simp only [map_smul,act,smul_eq_mul,sub_self]
  choose r hr using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp (residual j)
  refine ⟨v,r,fun j s => ?_⟩
  have eq := congrFun (hr j) s
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at eq
  rw [add_comm]
  symm
  apply eq_sub_iff_add_eq.mp
  simpa only [mul_comm] using eq

omit [Fintype L] in
private theorem applyCertificate
    (D : I → L → K) (X : I → A → K) (R : H → L → K)
    (c : A → L → K) (r : I → H → K)
    (h : ∀ j s, D j s = (∑ a, X j a * c a s) + ∑ e, R e s * r j e)
    (u : Dual K (L → K)) (hu : ∀ e, u (R e) = 0) :
    ∃ t : A → K, ∀ j, u (D j) = ∑ a, X j a * t a := by
  refine ⟨fun a => u (c a),fun j => ?_⟩
  have he : D j = (∑ a, X j a • c a) + ∑ e, r j e • R e := by
    funext s
    rw [h]
    simp [Finset.sum_apply,mul_comm]
  rw [he]
  simp [map_sum,hu]

end Certificate

section Transfer
variable {I L A H : Type} [Fintype I] [Fintype L] [Fintype A] [Fintype H]

private theorem continuousEval (u : Graver.Poly n) :
    Continuous (fun Q : Slot n → ℝ => aeval Q u) := by
  induction u using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact continuous_const
  | add u v hu hv => simp only [map_add]; exact hu.add hv
  | mul_X u i hu => simp only [map_mul,aeval_X]; exact hu.mul (continuous_apply i)

/-- Clearing a simultaneous denominator gives identities valid everywhere,
which can then be divided through in a neighborhood of the generic point. -/
private theorem nearbyCertificate {p : Slot n → ℝ} (gen : AlgebraicIndependent ℚ p)
    (D : I → L → Graver.Poly n) (X : I → A → Graver.Poly n) (R : H → L → Graver.Poly n)
    (c : A → L → FieldAt n) (r : I → H → FieldAt n)
    (h : ∀ j s, algebraMap _ (FieldAt n) (D j s) =
      (∑ a, algebraMap _ (FieldAt n) (X j a) * c a s) +
      ∑ e, algebraMap _ (FieldAt n) (R e s) * r j e) :
    ∀ᶠ Q in 𝓝 p, ∃ (C : A → L → ℝ) (T : I → H → ℝ),
      ∀ j s, aeval Q (D j s) = (∑ a, aeval Q (X j a) * C a s) +
      ∑ e, aeval Q (R e s) * T j e := by
  let f : (A × L) ⊕ (I × H) → FieldAt n :=
    Sum.elim (fun x => c x.1 x.2) (fun y => r y.1 y.2)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Graver.Poly n)) f
  change ∀ x, ∃ y, algebraMap (Graver.Poly n) (FieldAt n) y = d.val • f x at hd
  choose t ht using hd
  have clear (j : I) (s : L) : d.val * D j s =
      (∑ a, X j a * t (.inl (a,s))) + ∑ e, R e s * t (.inr (j,e)) := by
    apply IsFractionRing.injective (Graver.Poly n) (FieldAt n)
    simp only [map_mul,map_add,map_sum,ht,Algebra.smul_def,h,mul_add,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
    · exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _
  have nz : aeval p d.val ≠ 0 :=
    fun hz => nonZeroDivisors.ne_zero d.property (gen.eq_zero_of_aeval_eq_zero _ hz)
  filter_upwards [(continuousEval d.val).continuousAt.eventually_ne nz] with Q hn
  change aeval Q d.val ≠ 0 at hn
  refine ⟨fun a s => (aeval Q d.val)⁻¹ * aeval Q (t (.inl (a,s))),
    fun j e => (aeval Q d.val)⁻¹ * aeval Q (t (.inr (j,e))),fun j s => ?_⟩
  apply mul_left_cancel₀ hn
  rw [←map_mul,clear,map_add,map_sum,map_sum,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro x hx <;>
    rw [map_mul,mul_left_comm (aeval Q d.val),←mul_assoc (aeval Q d.val),
        mul_inv_cancel₀ hn,one_mul]

private theorem propagate {p : Slot n → ℝ} (gen : AlgebraicIndependent ℚ p)
    (D : I → L → Graver.Poly n) (X : I → A → Graver.Poly n) (R : H → L → Graver.Poly n)
    (generic : ∀ u : Dual (FieldAt n) (L → FieldAt n),
      (∀ e, u (fun s => algebraMap _ (FieldAt n) (R e s)) = 0) →
      ∃ t : A → FieldAt n, ∀ j, u (fun s => algebraMap _ (FieldAt n) (D j s)) =
        ∑ a, algebraMap _ (FieldAt n) (X j a) * t a) :
    ∀ᶠ Q in 𝓝 p, ∀ u : Dual ℝ (L → ℝ), (∀ e, u (fun s => aeval Q (R e s)) = 0) →
      ∃ t : A → ℝ, ∀ j, u (fun s => aeval Q (D j s)) = ∑ a, aeval Q (X j a) * t a := by
  obtain ⟨c,r,eq⟩ := certificate (fun j s => algebraMap _ (FieldAt n) (D j s))
    (fun j a => algebraMap _ (FieldAt n) (X j a))
    (fun e s => algebraMap _ (FieldAt n) (R e s)) generic
  filter_upwards [nearbyCertificate gen D X R c r eq] with Q hQ
  obtain ⟨C,T,h⟩ := hQ
  exact applyCertificate (fun j s => aeval Q (D j s)) (fun j a => aeval Q (X j a))
    (fun e s => aeval Q (R e s)) C T h

end Transfer

section Loads
variable {R S : Type} [CommRing R] [CommRing S]

private def weights (p : Slot n → R) (j : Fin n) : Generic.Axis → R
  | none => 1
  | some k => p (j,k)

/-- A coordinate of the augmented velocity is evaluation against a load. -/
private def atom (p : Slot n → R) (j : Fin n) : Generic.Axis → Slot n → R
  | none => -∑ k : Fin 3, p (j,k) • (Pi.single (j,k) 1 : Slot n → R)
  | some k => Pi.single (j,k) 1

private theorem eval_weights (f : R →+* S) (p : Slot n → R)
    (j : Fin n) (a : Generic.Axis) :
    f (weights p j a) = weights (f ∘ p) j a := by
  cases a <;> simp [weights]

private theorem eval_atom (f : R →+* S) (p : Slot n → R)
    (j : Fin n) (a : Generic.Axis) (s : Slot n) :
    f (atom p j a s) = atom (f ∘ p) j a s := by
  cases a <;> simp [atom,Finset.sum_apply,Pi.single_apply,apply_ite f]

end Loads
variable {B : Family (Edge n)} {i : Fin n}

private theorem genericFit (h : FirstFailure n) (w : Witness B)
    (li : valence B i = 5) (aType : ¬ HasPivot B i)
    (k : Generic.Axis) (u : Velocity n)
    (hu : ∀ e : { e // without B i e }, u (One.testRow false Zero.generic e.val) = 0) :
    ∃ t : Generic.Axis → FieldAt n, ∀ j : Label B i,
      u (atom Zero.generic j.val k) = ∑ a, weights Zero.generic j.val a * t a := by
  have hu' : u ∈ velocities (without B i) := by
    apply (Submodule.mem_dualAnnihilator u).mpr
    change Submodule.span _ _ ≤ LinearMap.ker u
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    exact hu ⟨e,he⟩
  obtain ⟨T,hT⟩ := all_affine h w li aType u hu'
  refine ⟨fun a => T ((Generic.axes n) a) k,fun j => ?_⟩
  have he : u (atom Zero.generic j.val k) = augment j.val u k := by
    cases k <;> simp [atom,augment,component,Zero.generic,map_sum]
  rw [he,← hT j,← (Generic.axes n).sum_repr (Generic.P j.val),map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  congr 1
  change (Generic.axes n).coord a (Generic.P j.val) = _
  rw [Generic.coord_P]
  cases a <;> rfl

private theorem nearbyFit {p : Slot n → ℝ} (gen : AlgebraicIndependent ℚ p)
    (h : FirstFailure n) (w : Witness B) (li : valence B i = 5) (aType : ¬ HasPivot B i) :
    ∀ᶠ Q in 𝓝 p, ∀ k : Generic.Axis, ∀ u : Dual ℝ (Slot n → ℝ), u ∈ vel Q (without B i) →
      ∃ t : Generic.Axis → ℝ, ∀ j : Label B i,
        u (atom Q j.val k) = ∑ a, weights Q j.val a * t a := by
  apply Filter.eventually_all.mpr
  intro k
  let z : Slot n → Graver.Poly n := MvPolynomial.X
  let D := fun j : Label B i => atom z j.val k
  let W := fun j : Label B i => weights z j.val
  let R := fun e : { e // without B i e } => One.testRow false z e.val
  have fit := propagate gen D W R
  have generic : (algebraMap (Graver.Poly n) (FieldAt n)) ∘ z = Zero.generic := rfl
  simp only [D,W,R,eval_atom,eval_weights,One.eval_row,generic] at fit
  filter_upwards [fit (genericFit h w li aType k)] with Q hQ
  let ρ := (aeval Q : Graver.Poly n →ₐ[ℚ] ℝ).toRingHom
  have real : ρ ∘ z = Q := by funext x; exact aeval_X _ _
  change ∀ u : Dual ℝ (Slot n → ℝ),
    (∀ e : { e // without B i e }, u (fun s => ρ (One.testRow false z e.val s)) = 0) →
    ∃ t : Generic.Axis → ℝ, ∀ j : Label B i, u (fun s => ρ (atom z j.val k s)) =
      ∑ a, ρ (weights z j.val a) * t a at hQ
  simp only [eval_atom,eval_weights,One.eval_row,real] at hQ
  intro u hu
  apply hQ u
  intro e
  exact (Submodule.mem_dualAnnihilator u).mp hu _ (Submodule.subset_span ⟨e.val,e.property,rfl⟩)

/-- The rational model puts the homogeneous coordinate first. In the
real model it is the final coordinate. -/
private def axisForm : Generic.Axis → Covector
  | none => LinearMap.proj 3
  | some k => LinearMap.proj k.castSucc

private theorem axisForm_column (Q : Slot n → ℝ) (j : Fin n) (k : Generic.Axis) :
    axisForm k (columnAt Q j) = weights Q j k := by
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

private theorem axisForm_vcol (Q : Slot n → ℝ) (j : Fin n) (u : Dual ℝ (Slot n → ℝ)) :
    (∑ k : Generic.Axis, u (atom Q j k) • axisForm k) =
      vcol Q j (fun x => u (Pi.single x 1)) := by
  ext y
  rw [Fintype.sum_option]
  simp [axisForm,atom,vcol,LinearMap.sum_apply,Fin.sum_univ_three,map_sum]
  ring

/-- At a low without a pivot in a first witness, interpolation for the
deleted system persists on a real neighborhood of every generic placement.
The neighborhood works simultaneously for all velocities. -/
theorem affineNearby {p : Slot n → ℝ} (gen : AlgebraicIndependent ℚ p)
    (h : FirstFailure n) (w : Witness B) (li : valence B i = 5) (aType : ¬ HasPivot B i) :
    ∀ᶠ Q in 𝓝 p, ∀ u : Dual ℝ (Slot n → ℝ), u ∈ vel Q (without B i) →
      ∃ M : Vec →ₗ[ℝ] Covector, ∀ j ∈ neighbors B i,
        M (columnAt Q j) = vcol Q j (fun x => u (Pi.single x 1)) := by
  filter_upwards [nearbyFit gen h w li aType] with Q hQ
  intro u hu
  choose t ht using fun k => hQ k u hu
  let F : Generic.Axis → Covector := fun k => ∑ a, t k a • axisForm a
  refine ⟨∑ k, (F k).smulRight (axisForm k),fun j hj => ?_⟩
  rw [LinearMap.sum_apply,← axisForm_vcol]
  apply Finset.sum_congr rfl
  intro k _
  rw [LinearMap.smulRight_apply,ht k ⟨j,hj⟩]
  simp [F,LinearMap.sum_apply,axisForm_column,mul_comm]

end Graver.Deletion

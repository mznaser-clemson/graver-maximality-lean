import Graver.Coprime.Plane
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # First-order constancy of the velocity plane

For a spatial position p, the derivative of the lifted map
(p, -〈p,p〉/2) is its augmented velocity. Thus the stationary-line
calculation can use symmetry of the second derivative directly. It
requires no factorization of a constant-rank map through a curve. -/

noncomputable section
namespace Graver.Deletion.Coprime
open Cross Common Submodule Filter
open scoped Topology

variable {x : Motion} {F : Motion → Vec}

private theorem second (hf : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (fderiv ℝ F) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl

def columnAt (F : Motion → Vec) (u : Motion) (y : Motion) := fderiv ℝ F y u

theorem column_derivative (hf : ContDiffAt ℝ 2 F x) (u : Motion) :
    DifferentiableAt ℝ (columnAt F u) x :=
  (second hf).clm_apply (differentiableAt_const _)

theorem mixed_partials (hf : ContDiffAt ℝ 2 F x) (s u : Motion) :
    fderiv ℝ (columnAt F s) x u = fderiv ℝ (columnAt F u) x s := by
  have sym := hf.isSymmSndFDerivAt (by simp)
  unfold columnAt
  rw [((second hf).hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv,
      ((second hf).hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simpa [ContinuousLinearMap.flip_apply] using sym u s


/-- A local rank-one field has stationary image line in every direction
killed by the differential. A cross multiplication avoids choosing any
differentiable normalized functional on the tangent bundle. -/
theorem stationary_column (hf : ContDiffAt ℝ 2 F x)
    (s u : Motion) (hs : columnAt F s x = 0) (hu : columnAt F u x ≠ 0)
    (one : ∀ᶠ y in 𝓝 x, ∃ l : Vec, ∀ t, ∃ a : ℝ, columnAt F t y = a • l) :
    fderiv ℝ (columnAt F u) x s ∈ span ℝ {columnAt F u x} := by
  obtain ⟨i,hi⟩ : ∃ i, columnAt F u x i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have he : (fun y => (columnAt F u y i) • columnAt F s y) =ᶠ[𝓝 x]
      (fun y => (columnAt F s y i) • columnAt F u y) := by
    filter_upwards [one] with y hy
    obtain ⟨l,h⟩ := hy
    obtain ⟨a,ha⟩ := h u
    obtain ⟨b,hb⟩ := h s
    simp only [ha,hb,Pi.smul_apply,smul_eq_mul,smul_smul]
    congr 1
    ring
  have du := column_derivative hf u
  have ds := column_derivative hf s
  have di := (differentiableAt_pi.mp du i).hasFDerivAt.smul ds.hasFDerivAt
  have dj := (differentiableAt_pi.mp ds i).hasFDerivAt.smul du.hasFDerivAt
  have eq := congrArg (fun f : Motion →L[ℝ] Vec => f u)
    (di.unique (dj.congr_of_eventuallyEq he))
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,hs,smul_zero,Pi.zero_apply,zero_smul,add_zero,zero_add] at eq
  rw [← mixed_partials hf s u]
  apply (Submodule.smul_mem_iff _ hi).mp
  rw [eq]
  exact Submodule.smul_mem _ _ (subset_span (Set.mem_singleton _))

/- Differentiable vector in a moving plane. The cross-multiplied
two-by-two minors recover its coefficients. -/
variable {p b y : Motion → Vec}

def minor (p b : Motion → Vec) (x : Motion) :=
  p x 0 * b x 1 - p x 1 * b x 0

theorem minor_diff (hp : DifferentiableAt ℝ p x) (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (minor p b) x := by
  have a := differentiableAt_pi.mp hp
  have d := differentiableAt_pi.mp hb
  exact ((a 0).mul (d 1)).sub ((a 1).mul (d 0))

theorem minor_coeff (p b y : Motion → Vec) (x : Motion)
    (h k : ℝ) (expr : y x = h • p x + k • b x) :
    minor y b x = minor p b x * h ∧ minor p y x = minor p b x * k := by
  simp only [minor,expr,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> ring

theorem plane_derivative (hp : DifferentiableAt ℝ p x) (hb : DifferentiableAt ℝ b x)
    (hy : DifferentiableAt ℝ y x) (ind : minor p b x ≠ 0)
    (near : ∀ᶠ z in 𝓝 x, y z ∈ span ℝ {p z,b z})
    (h k : ℝ) (expr : y x = h • p x + k • b x)
    (s : Motion) (dy : fderiv ℝ y x s ∈ span ℝ {y x}) :
    h • fderiv ℝ p x s + k • fderiv ℝ b x s ∈ span ℝ {p x,b x} := by
  have eq : (fun z => minor p b z • y z) =ᶠ[𝓝 x]
      (fun z => minor y b z • p z + minor p y z • b z) := by
    filter_upwards [near] with z hz
    obtain ⟨a,d,he⟩ := mem_span_pair.mp hz
    obtain ⟨e₁,e₂⟩ := minor_coeff p b y z a d he.symm
    rw [e₁,e₂,← he,smul_add,smul_smul,smul_smul]
  have lhs := (minor_diff hp hb).hasFDerivAt.smul hy.hasFDerivAt
  have rhs := ((minor_diff hy hb).hasFDerivAt.smul hp.hasFDerivAt).add
    ((minor_diff hp hy).hasFDerivAt.smul hb.hasFDerivAt)
  have e := congrArg (fun f : Motion →L[ℝ] Vec => f s)
    (lhs.unique (rhs.congr_of_eventuallyEq eq))
  obtain ⟨e₁,e₂⟩ := minor_coeff p b y x h k expr
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,e₁,e₂] at e
  let W := span ℝ {p x,b x}
  have pm : p x ∈ W := subset_span (by simp)
  have bm : b x ∈ W := subset_span (by simp)
  have ym : y x ∈ W := near.self_of_nhds
  have md : fderiv ℝ y x s ∈ W := (span_le.mpr (Set.singleton_subset_iff.mpr ym)) dy
  apply (W.smul_mem_iff ind).mp
  rw [smul_add,smul_smul,smul_smul]
  have l := W.add_mem (W.smul_mem (minor p b x) md)
    (W.smul_mem (fderiv ℝ (minor p b) x s) ym)
  rw [e,add_add_add_comm] at l
  exact (W.add_mem_iff_left (W.add_mem (W.smul_mem _ pm) (W.smul_mem _ bm))).mp l

variable {M : FieldMap} {A B : Test} {P Q : Covector} {c d : Vec}

/-- Lifted position chart and the moving dual basis on one transformed
fiber. The parameter directions already include the transformed tangent
frame. Individual nonzero anchor normalizations may be absorbed into the
lifted maps. The fourth component of the lift is minus half of the
squared norm, prior to the fixed dual change of basis. -/
structure LiftedChart (D : Coefficients M A B c d P Q) where
  origin : Motion
  curve : Fin 4 → Motion → Vec
  smooth : ∀ i, ContDiffAt ℝ 2 (curve i) origin
  w : Motion → Vec
  r : Motion → Vec
  dw : DifferentiableAt ℝ w origin
  dr : DifferentiableAt ℝ r origin
  wp : w origin = coordinates P
  rb : r origin = coordinates Q
  atPoint : ∀ i u, columnAt (curve i) u origin = D.t i u •
    (D.h i • w origin + D.k i • r origin)
  nearby : ∀ i, ∀ᶠ z in 𝓝 origin, ∃ l ∈ span ℝ {w z,r z},
    ∀ t, ∃ a : ℝ, columnAt (curve i) t z = a • l

namespace LiftedChart

variable {D : Coefficients M A B c d P Q} (C : LiftedChart D)

def L : Motion →ₗ[ℝ] Vec := (fderiv ℝ C.w C.origin).toLinearMap
def N : Motion →ₗ[ℝ] Vec := (fderiv ℝ C.r C.origin).toLinearMap

theorem stationary_lines (i : Fin 4) (s : Motion) (kill : D.t i s = 0) :
    D.h i • C.L s + D.k i • C.N s ∈ span ℝ {coordinates P,coordinates Q} := by
  have sep := (projection_consequences D.geo.sep D.projection).1
  have nz : minor C.w C.r C.origin ≠ 0 := by
    rw [minor,C.wp,C.rb]
    exact sep 0 1 (by decide)
  obtain ⟨u,hu⟩ : ∃ u, D.t i u = 1 := by
    obtain ⟨a,ha⟩ : ∃ a, D.t i a ≠ 0 := by
      by_contra! h
      exact D.tn i (LinearMap.ext h)
    exact ⟨(D.t i a)⁻¹ • a,by simp [ha]⟩
  let Y := columnAt (C.curve i) u
  have expr : Y C.origin = D.h i • C.w C.origin + D.k i • C.r C.origin := by
    simp [Y,C.atPoint,hu]
  have yn : Y C.origin ≠ 0 := by
    intro h
    have hh := minor_coeff C.w C.r Y C.origin (D.h i) (D.k i) expr
    apply mul_ne_zero nz (D.hn i)
    rw [← hh.1]
    simp [minor,h]
  have near := C.nearby i
  have dy := stationary_column (C.smooth i) s u (by simp [C.atPoint,kill]) yn
    (near.mono (fun _ h => by obtain ⟨l,_,hl⟩ := h; exact ⟨l,hl⟩))
  have mem : ∀ᶠ z in 𝓝 C.origin, Y z ∈ span ℝ {C.w z,C.r z} := by
    filter_upwards [near] with z hz
    obtain ⟨l,hl,hh⟩ := hz
    obtain ⟨a,ha⟩ := hh u
    unfold Y
    rw [ha]
    exact Submodule.smul_mem _ _ hl
  have result := plane_derivative C.dw C.dr (column_derivative (C.smooth i) u)
    nz mem _ _ expr s dy
  rw [C.wp,C.rb] at result
  exact result

end LiftedChart

/-- The physical lift whose derivative is the augmented velocity. -/
def lift (p : Motion → Three) (x : Motion) : Vec :=
  ![p x 0,p x 1,p x 2,-(p x ⬝ᵥ p x)/2]

theorem lift_smooth {p : Motion → Three} (h : ContDiffAt ℝ 2 p x) :
    ContDiffAt ℝ 2 (lift p) x := by
  have d := contDiffAt_pi.mp h
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact d 0
  · exact d 1
  · exact d 2
  · change ContDiffAt ℝ 2 (fun y => -(p y ⬝ᵥ p y)/2) x
    simp only [Matrix.vec3_dotProduct,div_eq_mul_inv,add_assoc]
    exact ((((d 0).mul (d 0)).add (((d 1).mul (d 1)).add ((d 2).mul (d 2)))).neg).mul
      contDiffAt_const

theorem lift_velocity {p : Motion → Three} (h : DifferentiableAt ℝ p x) (s : Motion) :
    columnAt (lift p) s x =
      ![fderiv ℝ p x s 0,fderiv ℝ p x s 1,fderiv ℝ p x s 2,-(p x ⬝ᵥ fderiv ℝ p x s)] := by
  have d := differentiableAt_pi.mp h
  have d' : DifferentiableAt ℝ (lift p) x := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact d 0
    · exact d 1
    · exact d 2
    · change DifferentiableAt ℝ (fun y => -(p y ⬝ᵥ p y)/2) x
      simp only [Matrix.vec3_dotProduct,div_eq_mul_inv,add_assoc]
      exact ((((d 0).mul (d 0)).add (((d 1).mul (d 1)).add ((d 2).mul (d 2)))).neg).mul
        (differentiableAt_const _)
  have proj (i : Fin 4) :
      columnAt (lift p) s x i = fderiv ℝ (fun z => lift p z i) x s := by
    have eq := ((ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp x
      d'.hasFDerivAt).fderiv
    exact (congrArg (fun f : Motion →L[ℝ] ℝ => f s) eq).symm
  have raw (i : Fin 3) :
      fderiv ℝ (fun z => p z i) x s = fderiv ℝ p x s i := by
    have eq := ((ContinuousLinearMap.proj i : Three →L[ℝ] ℝ).hasFDerivAt.comp x
      h.hasFDerivAt).fderiv
    exact congrArg (fun f : Motion →L[ℝ] ℝ => f s) eq
  funext i
  rw [proj]
  fin_cases i
  · exact raw 0
  · exact raw 1
  · exact raw 2
  · change fderiv ℝ (fun z => -(p z ⬝ᵥ p z)/2) x s = -(p x ⬝ᵥ fderiv ℝ p x s)
    have e (i : Fin 3) := (d i).hasFDerivAt.mul (d i).hasFDerivAt
    have eq := ((e 0).add ((e 1).add (e 2))).neg.mul (hasFDerivAt_const (𝕜 := ℝ) ((2 : ℝ)⁻¹) x)
    simp only [Matrix.vec3_dotProduct,div_eq_mul_inv,add_assoc]
    rw [eq.fderiv]
    simp [raw]
    ring

/-- A chart for each of the needed transformed fibers, with coordinate
jets using the derivatives of its own moving basis. -/
def SmoothTransport (D : Coefficients M A B c d P Q) : Prop :=
  ∃ X Y Z : Vec, ∀ q ∈ plane P Q, ∀ᶠ t : ℝ in 𝓝 0,
    ∃ C : LiftedChart D, ∀ s, MovingPath c d (coordinates P) (coordinates Q)
      (C.L s) (C.N s) (metric (A.flip s) (B.flip s)
        (fun i => M s (basisFrame i)) (X + t • q) Y Z)

theorem SmoothTransport.transport {D : Coefficients M A B c d P Q}
    (h : SmoothTransport D) : Transported D := by
  obtain ⟨X,Y,Z,paths⟩ := h
  refine ⟨X,Y,Z,fun q hq => ?_⟩
  filter_upwards [paths q hq] with t ht
  obtain ⟨C,ch⟩ := ht
  exact ⟨C.L,C.N,C.stationary_lines,ch⟩

theorem Restored.common_divisor_of_charts {G : Vec → Prop} {g : Vec → Motion}
    (R : Restored M A B G g) (H : FrameData M A B c d)
    (transport : ∀ P Q (D : Coefficients M A B c d P Q), SmoothTransport D) :
    ∃ f, ¬ IsUnit f ∧ ∀ i j, f ∣ Minors.minor (polynomials A) (polynomials B) i j :=
  R.common_divisor H (fun P Q D => (transport P Q D).transport)


section Exterior

def pair3 : Three →L[ℝ] Three →L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : Three →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : Three →L[ℝ] ℝ)

theorem pair3_apply (v w : Three) : pair3 v w = v ⬝ᵥ w := by
  simp [pair3,ContinuousLinearMap.sum_apply,dotProduct]

/-- Differentiate the pinned one-form in two constant tangent
directions, then cancel the common second derivative. -/
theorem exterior {a b : Motion → Three} (ha : ContDiffAt ℝ 2 a x)
    (hb : DifferentiableAt ℝ b x)
    (eq : ∀ᶠ y in 𝓝 x, ∀ t : Motion, (b y - a y) ⬝ᵥ (fderiv ℝ a y t) = 0)
    (s t : Motion) (hs : fderiv ℝ a x s = 0) :
    (fderiv ℝ b x s) ⬝ᵥ (fderiv ℝ a x t) = 0 := by
  have d := ha.differentiableAt (by norm_num)
  have h₂ := (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have identity (u v : Motion) :
      (b x - a x) ⬝ᵥ (fderiv ℝ (fderiv ℝ a) x u v) +
      (fderiv ℝ b x u - fderiv ℝ a x u) ⬝ᵥ (fderiv ℝ a x v) = 0 := by
    have zero : (fun y => pair3 (b y - a y) (fderiv ℝ a y v)) =ᶠ[𝓝 x] (fun _ => 0) :=
      eq.mono fun _ h => (pair3_apply _ _).trans (h v)
    have dif := (pair3.hasFDerivAt.comp x (hb.hasFDerivAt.sub d.hasFDerivAt)).clm_apply
      (h₂.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
    have de := dif.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq zero)
    have scalar := congrArg (fun f : Motion →L[ℝ] ℝ => f u) de
    simpa [ContinuousLinearMap.flip_apply,pair3_apply] using scalar
  have e := identity s t
  have e' := identity t s
  have sym := ha.isSymmSndFDerivAt (by simp)
  rw [hs,dotProduct_zero,add_zero,sym t s] at e'
  rw [hs,sub_zero,e',zero_add] at e
  exact e

def moved (q : Three) (u : Three) : Three := ![q ⬝ᵥ u,u 1,u 2]

/-- Three-space chart data for transformations whose inverse has first
column e₀ + r q and unchanged other columns. Coordinates in each
transformed tangent chart are chosen so that its derivative is the
inverse transpose applied to the original velocity. -/
def PhysicalVariation (a b : Motion → Covector) (p : Vec) :=
  (∀ s, a s p = 0) → ∃ u v : Motion → Three,
    (∀ s, u s = 0 ↔ a s = 0) ∧ (∀ s, v s = 0 ↔ b s = 0) ∧
    ∀ q : Three, ∀ᶠ r : ℝ in 𝓝 0,
      ∃ (f g : Motion → Three) (o : Motion), ContDiffAt ℝ 2 f o ∧ DifferentiableAt ℝ g o ∧
       (∀ᶠ y in 𝓝 o, ∀ t : Motion, (g y - f y) ⬝ᵥ (fderiv ℝ f y t) = 0) ∧
       (∀ t, fderiv ℝ f o t = moved (![1,0,0]+r • q) (u t)) ∧
       (∀ t, fderiv ℝ g o t = moved (![1,0,0]+r • q) (v t))

theorem PhysicalVariation.metric {a b : Motion → Covector} {p : Vec}
    (H : PhysicalVariation a b p) : MetricVariation a b p := by
  intro h
  obtain ⟨u,v,hu,hv,charts⟩ := H h
  refine ⟨u,v,hu,hv,fun s hs t q => ?_⟩
  refine ⟨![1,0,0], v s 1 * u t 1 + v s 2 * u t 2, ?_⟩
  filter_upwards [charts q] with r hr
  obtain ⟨f,g,o,hf,hg,form,df,dg⟩ := hr
  have zero : fderiv ℝ f o s = 0 := by
    rw [df,hs]
    funext i
    fin_cases i <;> simp [moved]
  have eq := exterior hf hg form s t zero
  rw [dg,df] at eq
  simpa only [moved,Matrix.vec3_dotProduct,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,add_assoc] using eq

end Exterior


/-- A version of the frame data requiring actual spatial charts for
metric variation. No differentiated orthogonality is postulated. -/
structure SpatialFrameData (M : FieldMap) (A B : Test) (c d : Vec) : Prop where
  diag : ∀ i s, M s (basisFrame i) (basisFrame i) = 0
  ac : A c = 0
  bd : B d = 0
  anchors : ∀ i j, PhysicalVariation (fun s => M s (basisFrame i))
    (fun s => M s (basisFrame j)) (basisFrame j)
  outer : ∀ i, PhysicalVariation (fun s => M s (basisFrame i)) A.flip c
  generic : (∀ i, ¬ (∀ s, M s (basisFrame i) = A.flip s)) →
    (∀ i, ¬ (∀ s, M s (basisFrame i) = B.flip s)) →
    (∀ i, c i ≠ 0) ∧ (∀ i, d i ≠ 0) ∧ Separated c d

theorem SpatialFrameData.frame (h : SpatialFrameData M A B c d) : FrameData M A B c d :=
  ⟨h.diag,h.ac,h.bd,fun i j => (h.anchors i j).metric,fun i => (h.outer i).metric,h.generic⟩

theorem Restored.common_divisor_of_spatial_charts {G : Vec → Prop} {g : Vec → Motion}
    (R : Restored M A B G g) (H : SpatialFrameData M A B c d)
    (transport : ∀ P Q (D : Coefficients M A B c d P Q), SmoothTransport D) :
    ∃ f, ¬ IsUnit f ∧ ∀ i j, f ∣ Minors.minor (polynomials A) (polynomials B) i j :=
  R.common_divisor_of_charts H.frame transport

end Graver.Deletion.Coprime


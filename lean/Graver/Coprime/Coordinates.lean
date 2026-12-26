import Graver.Coprime.Persistence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Raw chart coordinates

Use Cramer's numerator lists before projective normalization. The same
denominator occurs for both points and can be included in the four
homogeneous scale factors. -/
noncomputable section
namespace Graver.Deletion.Coprime.Persistence
open Matrix Cross Common Filter Graver.Divisor
open scoped Topology

variable {σ : Type*} {F : Motion → σ → ℝ} {x : Motion}

abbrev Square := Matrix (Fin 4) (Fin 4) ℝ

def columns (A : Frame) : Square := of fun i j => A j i

theorem positions (A : Frame) (v : Vec) : (columns A) *ᵥ v = position A v := by
  funext i
  simp [position,mulVec,dotProduct,columns,mul_comm]

theorem regular_det {A : Motion → Square} (ha : ∀ i j, Regular F x (fun y => A y i j)) :
    Regular F x (fun y => (A y).det) := by
  simp only [det_apply']
  apply Regular.sum _ (fun y s => ((Equiv.Perm.sign s : ℤ) : ℝ) * ∏ i, A y (s i) i)
  intro s
  have c : Regular F x (fun _ => ((Equiv.Perm.sign s : ℤ) : ℝ)) := by
    simpa using Regular.constant (F:=F) (x:=x) (Equiv.Perm.sign s : ℤ)
  apply c.mul
  simp only [Fin.prod_univ_four]
  exact (((ha _ _).mul (ha _ _)).mul (ha _ _)).mul (ha _ _)

theorem regular_cramer {A : Motion → Frame} {v : Motion → Vec}
    (ha : ∀ i, RegularVec F x (fun y => A y i)) (hv : RegularVec F x v) :
    RegularVec F x (fun y => (columns (A y)).cramer (v y)) := by
  intro k
  simp only [cramer_apply]
  apply regular_det
  intro i j
  by_cases h : j = k
  · simp only [updateCol_apply,if_pos h]
    exact hv i
  · simp only [updateCol_apply,if_neg h]
    exact ha j i

theorem regular_project {A : Motion → Frame} {v : Motion → Vec}
    (ha : ∀ i, RegularVec F x (fun y => A y i)) (hv : RegularVec F x v) :
    RegularVec F x (fun y => project (A y) (v y)) :=
  fun i => Regular.sum Finset.univ (fun y j => v y j * A y i j)
    (fun j => (hv j).mul (ha i j))

def solve (A : Frame) (v : Vec) : Vec := (columns A).det⁻¹ • (columns A).cramer v

theorem solve_eq {A : Frame} (ha : (columns A).det ≠ 0) (v : Vec) :
    position A (solve A v) = v := by
  rw [← positions,solve,mulVec_smul,mulVec_cramer,inv_smul_smul₀ ha]

theorem position_unique {A : Frame} (ha : (columns A).det ≠ 0) :
    Function.Injective (position A) := by
  intro u v h
  apply Matrix.mulVec_injective_of_isUnit ((columns A).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha))
  rw [positions,positions,h]

theorem diff_det {M : ℝ → Square} (h : ∀ i j, DifferentiableAt ℝ (fun t => M t i j) 0) :
    DifferentiableAt ℝ (fun t => (M t).det) 0 := by
  simp only [det_apply',Fin.prod_univ_four]
  fun_prop

theorem solve_jet {J : ℝ → Frame} {X : ℝ → Vec} {c u : Vec} {K : Frame}
    (hj : ∀ i, Jet (fun t => J t i) (basisFrame i) (K i))
    (hx : Jet X c u) :
    ∃ v, Jet (fun t => solve (J t) (X t)) c v ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), position (J t) (solve (J t) (X t)) = X t := by
  have hd (i j) : DifferentiableAt ℝ (fun t => columns (J t) i j) 0 :=
    ((hj j).2 i).differentiableAt
  have he : columns (J 0) = 1 := by
    ext i j
    simp [columns,(hj j).1,basisFrame,Pi.single_apply,one_apply,eq_comm]
  have hn : (columns (J 0)).det ≠ 0 := by simp [he]
  have cm (i) : DifferentiableAt ℝ (fun t => (columns (J t)).cramer (X t) i) 0 := by
    simp only [cramer_apply]
    apply diff_det
    intro j k
    by_cases e : k = i
    · simp only [updateCol_apply,if_pos e]
      exact (hx.2 j).differentiableAt
    · simp only [updateCol_apply,if_neg e]
      exact hd j k
  have ds (i) : DifferentiableAt ℝ (fun t => solve (J t) (X t) i) 0 :=
    ((diff_det hd).inv hn).mul (cm i)
  refine ⟨_,⟨?_,fun i => (ds i).hasDerivAt⟩,?_⟩
  · apply position_unique hn
    rw [solve_eq hn,← positions,he,one_mulVec,hx.1]
  · exact ((diff_det hd).continuousAt.eventually_ne hn).mono fun t h => solve_eq h (X t)

open Projective

/-- H converts raw homogeneous columns into pulled-back anchor coordinates.
Their normalization factors can vary freely and independently. -/
structure Match (A J : Frame) (a b w r X Y W R : Vec) where
  H : Change
  l : Vec
  l₁ : ℝ
  l₂ : ℝ
  nl : ∀ i, l i ≠ 0
  n₁ : l₁ ≠ 0
  n₂ : l₂ ≠ 0
  anchors : ∀ i, J i = l i • H (A i)
  first : X = l₁ • H a
  second : Y = l₂ • H b
  left : ∀ z, W ⬝ᵥ H z = w ⬝ᵥ z
  right : ∀ z, R ⬝ᵥ H z = r ⬝ᵥ z

variable {A J : Frame} {a b w r X Y W R : Vec}

theorem Match.projection (m : Match A J a b w r X Y W R) :
    Projection (project A w) (project A r) (project J W) (project J R) := by
  refine ⟨1,m.l,one_ne_zero,m.nl,?_,?_⟩
  · intro i
    change W ⬝ᵥ J i = 1 * (w ⬝ᵥ A i) * m.l i
    rw [m.anchors,dotProduct_smul,m.left,one_mul,smul_eq_mul,mul_comm]
  · intro i
    change R ⬝ᵥ J i = (r ⬝ᵥ A i) * m.l i
    rw [m.anchors,dotProduct_smul,m.right,smul_eq_mul,mul_comm]

theorem position_sum (A : Frame) (v : Vec) : position A v = ∑ i, v i • A i := by
  funext i
  simp [position,Finset.sum_apply]

theorem Match.scaled (m : Match A J a b w r X Y W R)
    {v : Vec} {s : ℝ} {u : Vec} (e : position J v = s • m.H u) :
    ∀ i, (columns A).det * (v i * m.l i) = s * (columns A).cramer u i := by
  have hu : position A (fun i => v i * m.l i) = s • u := by
    apply m.H.injective
    rw [position_sum,map_sum,map_smul,← e,position_sum]
    simp only [m.anchors,smul_smul,map_smul]
  have h := congrArg (columns A).cramer hu
  rw [← positions,cramer_eq_adjugate_mulVec,cramer_eq_adjugate_mulVec,
    mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,mulVec_smul] at h
  intro i
  rw [cramer_eq_adjugate_mulVec]
  exact congrFun h i

theorem Match.point_lists (m : Match A J a b w r X Y W R)
    {u v : Vec} (hn : (columns A).det ≠ 0)
    (hu : position J u = X) (hv : position J v = Y) :
    Projection ((columns A).cramer a) ((columns A).cramer b) u v := by
  refine ⟨m.l₁ / m.l₂,fun i => m.l₂ / ((columns A).det * m.l i),
    div_ne_zero m.n₁ m.n₂,fun i => div_ne_zero m.n₂ (mul_ne_zero hn (m.nl i)),?_,?_⟩
  · intro i
    have hi := m.scaled (hu.trans m.first) i
    have l := m.nl i
    have n := m.n₂
    field_simp
    linarith only [hi]
  · intro i
    have hi := m.scaled (hv.trans m.second) i
    have l := m.nl i
    field_simp
    linarith only [hi]

theorem Match.nonsingular (m : Match A basisFrame a b w r X Y W R) :
    (columns A).det ≠ 0 := by
  let B : Square := of fun i j => m.l i * m.H (basisFrame j) i
  apply det_ne_zero_of_right_inverse (B := B)
  ext i j
  let u := m.H (basisFrame j)
  have eq : position A (fun k => B k j) = basisFrame j := by
    apply m.H.injective
    have h : position basisFrame u = u := by
      funext k
      simp [position,basisFrame,Pi.single_apply]
    rw [position_sum,map_sum]
    change _ = u
    conv => rhs; rw [← h,position_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,m.anchors,smul_smul]
    simp [B,u,mul_comm]
  rw [← positions] at eq
  simpa [mul_apply,mulVec,dotProduct,one_apply,basisFrame,Pi.single_apply,eq_comm] using congrFun eq i

def linePath (x s : Motion) (t : ℝ) := x + t • s

@[simp] theorem linePath_zero (x s : Motion) : linePath x s 0 = x := by simp [linePath]

theorem linePath_deriv (x s : Motion) : HasDerivAt (linePath x s) s 0 := by
  simpa only [one_smul,id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const s).const_add x)

theorem line_jet {f : Motion → Vec} (h : DifferentiableAt ℝ f x) (s : Motion) :
    Jet (fun t => f (linePath x s t)) (f x) (fderiv ℝ f x s) := by
  refine ⟨by simp,hasDerivAt_pi.mp ?_⟩
  have hf : HasFDerivAt f (fderiv ℝ f x) (linePath x s 0) := by simpa using h.hasFDerivAt
  exact hf.comp_hasDerivAt _ (linePath_deriv x s)

variable {M : FieldMap} {S T : Coprime.Test} {c d : Vec} {P Q : Covector}
  {D : Coefficients M S T c d P Q}

def PhysicalPoint (L : Change) (p : Vec) (f : Motion → Covector)
    (x : Motion) (U : Motion → Vec) :=
  U x = point L p ∧ DifferentiableAt ℝ U x ∧
    ∀ s, fderiv ℝ U x s = spatialPart (velocity L p (f s))

theorem PhysicalPoint.jet {L : Change} {p : Vec} {f : Motion → Covector}
    {U : Motion → Vec} (h : PhysicalPoint L p f x U) (s : Motion) :
    Jet (fun t => U (linePath x s t)) (point L p) (spatialPart (velocity L p (f s))) := by
  rw [← h.1,← h.2.2]
  exact line_jet h.2.1 s

/-- An unnormalized chart of six raw and six physical positions.
No lists of anchor coordinates, cross ratios, derivative paths or
persistence of the classification are required here. -/
structure RawChart (L : Change) (C : Chart D σ) where
  X : Motion → Vec
  Y : Motion → Vec
  Z : Motion → Frame
  a : Motion → Vec
  b : Motion → Vec
  A : Motion → Frame
  sx : PhysicalPoint L c (fun s => S.flip s) C.x X
  sy : PhysicalPoint L d (fun s => T.flip s) C.x Y
  sz : ∀ i, PhysicalPoint L (basisFrame i) (fun s => M s (basisFrame i)) C.x
    (fun y => Z y i)
  ra : RegularVec C.F C.x a
  rb : RegularVec C.F C.x b
  rA : ∀ i, RegularVec C.F C.x (fun y => A y i)
  align : ∀ᶠ y in 𝓝 C.x,
    Nonempty (Match (A y) (fun i => scale L (basisFrame i) • L (Z y i))
      (a y) (b y) (C.w y) (C.b y)
      (scale L c • L (X y)) (scale L d • L (Y y)) (C.lifted.w y) (C.lifted.r y))

theorem RawChart.rational {L : Change} {C : Chart D σ}
    (G : RawChart L C) (hc : scale L c ≠ 0) (hd : scale L d ≠ 0)
    (ha : ∀ i, scale L (basisFrame i) ≠ 0) (s : Motion) :
    RationalPath L C s := by
  let path := linePath C.x s
  let X := G.X ∘ path
  let Y := G.Y ∘ path
  let Z := fun i t => G.Z (path t) i
  let I := fun t i => pulled L (basisFrame i) (Z i) t
  let U := pulled L c X
  let V := pulled L d Y
  have jX := G.sx.jet s
  have jY := G.sy.jet s
  have jZ := fun i => (G.sz i).jet s
  obtain ⟨u,v,z⟩ := pull_data L c d (S.flip s) (T.flip s)
    (fun i => M s (basisFrame i)) hc hd ha X Y Z jX jY jZ
  obtain ⟨i,xi,pi⟩ := solve_jet (J:=I) z u
  obtain ⟨j,yj,pj⟩ := solve_jet (J:=I) z v
  have jw := line_jet C.lifted.dw s
  have jr := line_jet C.lifted.dr s
  rw [C.lifted.wp] at jw
  rw [C.lifted.rb] at jr
  refine ⟨X,Y,Z,fun t => solve (I t) (U t),fun t => solve (I t) (V t),
    C.lifted.w ∘ path,C.lifted.r ∘ path,i,j,jX,jY,jZ,xi,yj,jw,jr,pi,pj,?_⟩
  have tend : Tendsto path (𝓝 0) (𝓝 C.x) := by
    simpa only [linePath_zero,path] using (linePath_deriv C.x s).continuousAt.tendsto
  have ne : (columns (G.A C.x)).det ≠ 0 := by
    obtain ⟨m⟩ := G.align.self_of_nhds
    have zero : (fun i => scale L (basisFrame i) • L (G.Z C.x i)) = basisFrame := by
      funext k
      rw [show G.Z C.x k = point L (basisFrame k) from (G.sz k).1]
      exact pull_point L _ (ha k)
    rw [zero] at m
    exact m.nonsingular
  have ne' := nz_near C.generic
    (regular_det (A := fun y => columns (G.A y)) (fun i j => G.rA j i)) ne
  refine ⟨⟨path,tend,linePath_zero C.x s,_,_,_,_,
    regular_cramer G.rA G.ra,regular_cramer G.rA G.rb,
    regular_project G.rA C.rw,regular_project G.rA C.rb,?_,?_⟩⟩
  · filter_upwards [tend.eventually G.align,tend.eventually ne',pi,pj] with t h n p q
    exact h.some.point_lists n p q
  · exact (tend.eventually G.align).mono fun _ h => h.some.projection

def RawTransport (σ : Type*) (D : Coefficients M S T c d P Q) :=
  ∃ L : Change, scale L c ≠ 0 ∧ scale L d ≠ 0 ∧ (∀ i, scale L (basisFrame i) ≠ 0) ∧
    ∀ q ∈ plane P Q, ∀ᶠ t : ℝ in 𝓝 0, ∀ ht,
      ∃ C : Chart D σ, Nonempty (RawChart (shifted L q t ht) C)

theorem RawTransport.transport (raw : RawTransport σ D) : Transport σ D := by
  obtain ⟨L,hc,hd,ha,h⟩ := raw
  refine ⟨L,hc,hd,ha,fun q hq => ?_⟩
  have slot (p : Vec) (h : scale L p ≠ 0) :
      ∀ᶠ t : ℝ in 𝓝 0, ∀ ht, scale (shifted L q t ht) p ≠ 0 := by
    have ce : ContinuousAt (fun t : ℝ => scale L p -
        ((L.symm p) 0 / (1+t*(L.symm q) 0)) * (t * (L.symm q) 3)) 0 := by
      fun_prop (disch := simp)
    filter_upwards [ce.eventually_ne (y := 0) (by simpa using h)] with t hne
    exact fun _ => hne
  have good := Filter.eventually_all.mpr fun i => slot (basisFrame i) (ha i)
  filter_upwards [slot c hc,slot d hd,good,h q hq] with t pc pd pa ch
  intro ht
  obtain ⟨C,⟨G⟩⟩ := ch ht
  exact ⟨C,G.rational (pc ht) (pd ht) (fun i => pa i ht)⟩

theorem common_divisor_of_raw {G : Vec → Prop} {g : Vec → Motion}
    (R : Restored M S T G g) (H : FrameData M S T c d)
    (h : ∀ P Q (D : Coefficients M S T c d P Q), RawTransport σ D) :
    ∃ p, ¬ IsUnit p ∧ ∀ i j, p ∣ Minors.minor (polynomials S) (polynomials T) i j :=
  common_divisor R H (fun P Q D => (h P Q D).transport)

end Graver.Deletion.Coprime.Persistence

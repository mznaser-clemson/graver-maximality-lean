import Graver.Frame.Match

/-! # Transformed pinned charts in the coprime case -/

noncomputable section
namespace Graver.Deletion.Coprime.Pinned
open Common Cross Matrix Filter Topology Projective
open Spokes Placement Realization Anchors Persistence
open Graver.Divisor hiding point velocity

variable {n : ℕ} {U X : Finset (Fin n)} {B : Family (Edge n)}
  {z : Slot n → ℝ} {v : Fin n} {T : Change}

abbrev Pick (z : Slot n → ℝ) (U X : Finset (Fin n)) (B : Family (Edge n)) (v : Fin n) :=
  Selection (equations (U.erase v) X (without B v)) z

variable (D : Anchors z v) (e : BasisAfter z U X B v) (δ : Pick z U X B v)
  {P Q : Covector} {i j : Fin n}

def rawTest (δ : Pick z U X B v) (F : Three → Slot n → ℝ)
    (a i : Fin n) (j : Fin 3) (y : Three) :=
  (xyz (F y) a - xyz (F y) i) ⬝ᵥ xyz (raw δ (F y) (Pi.single j 1)) i

theorem rawTest_regular (F : Three → Slot n → ℝ) (a i : Fin n) (j : Fin 3) :
    Regular F 0 (rawTest δ F a i j) :=
  ((label_reg (F:=F) (slots a)).sub (label_reg (slots i))).dot
    (fun k => raw_regular δ F j (i,k))

def changeParam : Three →ₗ[ℝ] Three :=
  (mat δ z).det • (e.symm.toLinearMap.comp δ.frame.toLinearMap)

theorem changed (s : Three) :
    (e (changeParam e δ s)).val = raw δ z s := by
  rw [raw_base]
  simp [changeParam]

theorem change_onto : Function.Surjective (changeParam e δ) := by
  intro s
  obtain ⟨t,ht⟩ := δ.frame.surjective ((mat δ z).det⁻¹ • e s)
  refine ⟨t,?_⟩
  apply e.injective
  apply Subtype.ext
  rw [changed,raw_base,ht,Submodule.coe_smul_of_tower,smul_inv_smul₀ δ.nonsingular]

theorem base_field (F : Three → Slot n → ℝ) (h0 : F 0 = z) (k : Fin 4) (s : Motion) :
    dual D.L (rawField δ F (D.a k) 0 s) =
      coordinates (D.normalized e (changeParam e δ s) (basisFrame k)) := by
  rw [D.at_label]
  change dual D.L (aug (xyz (F 0) (D.a k)) (xyz (raw δ (F 0) s) (D.a k))) = _
  rw [h0,← changed e δ,dual_aug]
  change coordinates ((cov (aug (xyz z (D.a k)) (motion e (D.a k) (changeParam e δ s)))).comp _) = _
  rw [cov_test]
  rfl

theorem base_test (F : Three → Slot n → ℝ) (h0 : F 0 = z) (k : Fin 4) (i : Fin n)
    (j : Fin 3) :
    rawTest δ F (D.a k) i j 0 =
      D.testRow e i (basisFrame k) (changeParam e δ (Pi.single j 1)) := by
  change _ = test e i (D.L (basisFrame k)) _
  rw [D.cols,test_value]
  unfold rawTest
  rw [h0]
  simp only [dotProduct,xyz,Pi.sub_apply,selectSlots,slots,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply,changed]

variable (C : Coefficients (D.normalized e) (D.testRow e i) (D.testRow e j)
    (D.position i) (D.position j) P Q)

include C δ in
theorem recover_at (F : Three → Slot n → ℝ) (h0 : F 0 = z) (H : Generic F 0) :
    ∃ w r : Three → Vec, RegularVec F 0 w ∧ RegularVec F 0 r ∧
       dual D.L (w 0) = coordinates P ∧ dual D.L (r 0) = coordinates Q := by
  let a := fun k => rawTest δ F (D.a k) i
  let b := fun k => rawTest δ F (D.a k) j
  let d := fun k => (C.t k).comp (changeParam e δ)
  have dn (k) : d k ≠ 0 := by
    intro h
    apply C.tn k
    apply LinearMap.ext
    intro s
    obtain ⟨u,rfl⟩ := change_onto e δ s
    exact LinearMap.congr_fun h u
  obtain ⟨l,hl⟩ := unit_rate (dn 0)
  obtain ⟨m,hm⟩ := unit_rate (dn 1)
  let det := fun y => a 0 l y * b 1 m y - a 1 m y * b 0 l y
  have ne : det 0 ≠ 0 := by
    have eq : det 0 = (C.h 0 * C.k 1 - C.h 1 * C.k 0) *
        d 0 (Pi.single l 1) * d 1 (Pi.single m 1) := by
      simp only [det,a,b,base_test D e δ F h0,C.ea,C.eb,LinearMap.smul_apply,
        smul_eq_mul,d,LinearMap.comp_apply]
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (C.distinct_lines 0 1 (by decide)) hl) hm
  have ra (k t) : Regular F 0 (a k t) := rawTest_regular δ F _ _ _
  have rb (k t) : Regular F 0 (b k t) := rawTest_regular δ F _ _ _
  have rd : Regular F 0 det := ((ra 0 l).mul (rb 1 m)).sub ((ra 1 m).mul (rb 0 l))
  have ri := reciprocal H rd ne
  have u (k t) : dual D.L (rawField δ F (D.a k) 0 (Pi.single t 1)) =
      a k t 0 • coordinates P + b k t 0 • coordinates Q := by
    rw [base_field D e δ F h0,C.fac]
    simp only [a,b,base_test D e δ F h0]
    funext s
    simp [coordinates]
  have ru := fun k => rawField_reg δ F (D.a k)
  refine ⟨_,_,RegularVec.smul ri
    ((RegularVec.smul (rb 1 m) (ru 0 l)).sub (RegularVec.smul (rb 0 l) (ru 1 m))),
    RegularVec.smul ri
    ((RegularVec.smul (ra 0 l) (ru 1 m)).sub (RegularVec.smul (ra 1 m) (ru 0 l))),?_,?_⟩
  · simp only [map_smul,map_sub,u]
    apply (inv_smul_eq_iff₀ ne).mpr
    unfold det
    module
  · simp only [map_smul,map_sub,u]
    apply (inv_smul_eq_iff₀ ne).mpr
    unfold det
    module

def raised (T : Change) (a : ℝ) : Vec →L[ℝ] Vec :=
  (LinearMap.toContinuousLinearMap (a • (dual T.symm).toLinearMap))

def curve (T : Change) (G : Three → Slot n → ℝ) (i : Fin n) (y : Three) : Vec :=
  raised T (weight (T.trans D.L) (xyz z i)) (lift (label G (slots i)) y)

theorem curve_smooth {G : Three → Slot n → ℝ} (hs : ContDiffAt ℝ 2 G 0) (i : Fin n) :
    ContDiffAt ℝ 2 (curve D T G i) 0 :=
  (raised T _).contDiff.contDiffAt.comp _ (lift_smooth
    ((selectSlots (slots i)).contDiff.contDiffAt.comp _ hs))

theorem curve_column {G : Three → Slot n → ℝ} {y : Three}
    (hy : ContDiffAt ℝ 2 G y) (i : Fin n) (s : Motion) :
    columnAt (curve D T G i) s y = weight (T.trans D.L) (xyz z i) •
      dual T.symm (aug (xyz (G y) i) (xyz (fderiv ℝ G y s) i)) := by
  have a : ContDiffAt ℝ 2 (label G (slots i)) y :=
    (selectSlots (slots i)).contDiff.contDiffAt.comp _ hy
  let R := raised T (weight (T.trans D.L) (xyz z i))
  have eq : columnAt (curve D T G i) s y = R (columnAt (lift (label G (slots i))) s y) := by
    unfold columnAt
    rw [show curve D T G i = R ∘ lift (label G (slots i)) from rfl,
      fderiv_comp y R.differentiableAt ((lift_smooth a).differentiableAt (by norm_num)),
      R.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  rw [eq,lift_velocity (a.differentiableAt (by norm_num)),label_deriv _ (hy.differentiableAt (by norm_num))]
  rfl

structure Transformed (T : Change) (G : Three → Slot n → ℝ) : Prop where
  valid : allowed (T.trans D.L) z
  start : G 0 = chartPoint (T.trans D.L) z
  smooth : ContDiffAt ℝ 2 G 0
  derivative : ∀ t, fderiv ℝ G 0 t = push (T.trans D.L) z (e t).val
  tangent : ∀ᶠ y in 𝓝 (0 : Three), ∀ t, fderiv ℝ G y t ∈
    pinnedKernel (equations (U.erase v) X (without B v)) (G y)

def original (T : Change) (G : Three → Slot n → ℝ) (y : Three) :=
  chartPoint (T.trans D.L).symm (G y)

variable {G : Three → Slot n → ℝ} (H : Transformed D e T G)

include H

theorem start : original D T G 0 = z := by
  rw [original,H.start,inverse_point H.valid]

theorem generic (gen : AlgebraicIndependent ℚ z) : Generic (original D T G) 0 := by
  refine ⟨by rwa [start D e H],?_⟩
  have ht : allowed (T.trans D.L).symm (G 0) := by rw [H.start]; exact inverse_allowed H.valid
  exact differentiableAt_pi.mp
    ((smooth_chartPoint ht).comp 0 (H.smooth.differentiableAt (by norm_num)))

theorem near_allowed : ∀ᶠ y in 𝓝 (0 : Three), allowed (T.trans D.L).symm (G y) :=
  H.smooth.continuousAt.tendsto.eventually
    (allowed_near (by rw [H.start];exact inverse_allowed H.valid))

theorem column_zero (k : Fin 4) (s : Three) :
    columnAt (curve D T G (D.a k)) s 0 =
      coordinates (D.normalized e s (basisFrame k)) := by
  rw [curve_column D H.smooth,H.start,H.derivative,chartPoint,at_each,
    push_xyz,dual_push (H.valid _),dual_aug,D.at_label]
  change coordinates ((cov (aug (xyz z (D.a k)) (motion e (D.a k) s))).comp _) = _
  rw [cov_test]
  rfl

theorem covered (gen : AlgebraicIndependent ℚ z) (i : Fin n) :
    ∀ᶠ y in 𝓝 (0 : Three), ∀ u, ∃ s,
      dual D.L (rawField δ (original D T G) i y s) = columnAt (curve D T G i) u y := by
  have gt : Tendsto (original D T G) (𝓝 0) (𝓝 z) := by
    have hd := (differentiableAt_pi.mpr (generic D e H gen).smooth).continuousAt.tendsto
    rwa [start D e H] at hd
  filter_upwards [H.tangent,near_allowed D e H,H.smooth.eventually (by simp),
    gt.eventually (open_pivot δ δ.nonsingular)] with y h n hs nz
  intro u
  let L := T.trans D.L
  let W := push L.symm (G y) (fderiv ℝ G y u)
  let s := read δ (original D T G y) W
  have eq : raw δ (original D T G y) s = W := raw_read_mem δ nz (push_mem n (h u))
  let a := weight L (xyz z i)
  let b := weight L.symm (xyz (G y) i)
  refine ⟨a • b • s,?_⟩
  rw [map_smul,map_smul,map_smul,map_smul,curve_column D hs]
  change a • b • dual D.L (aug (xyz (original D T G y) i)
    (xyz (raw δ (original D T G y) s) i)) = _
  rw [eq]
  exact congrArg (a • ·) (dual_back (n i) (xyz (fderiv ℝ G y u) i))

include C δ in
theorem lifted_chart (gen : AlgebraicIndependent ℚ z) :
    ∃ R : Persistence.Chart C (Slot n),
      R.x = 0 ∧ R.F = original D T G ∧ R.E = (fun _ => dual D.L) := by
  let F := original D T G
  have h0 := start D e H
  have g := generic D e H gen
  obtain ⟨w,r,hw,hr,p,q⟩ := recover_at D e δ C F h0 g
  have smoothE : Differentiable ℝ (dual D.L) :=
    (dual D.L).toLinearMap.toContinuousLinearMap.differentiable
  have atPoint (k s) : columnAt (curve D T G (D.a k)) s 0 =
      C.t k s • (C.h k • coordinates P + C.k k • coordinates Q) := by
    rw [column_zero D e H,C.fac,C.ea,C.eb]
    funext l
    simp [coordinates]
    ring
  refine ⟨⟨F,0,g,fun k => rawField δ F (D.a k),fun k => rawField_reg δ F _,
    w,r,hw,hr,fun _ => dual D.L,
    smoothE.differentiableAt.comp _ (hw.differentiable g.smooth),
    smoothE.differentiableAt.comp _ (hr.differentiable g.smooth),
    p,q,fun k => curve D T G (D.a k),fun _ => curve_smooth D H.smooth _,
    atPoint,?_,fun _ => covered D e δ H gen _⟩,rfl,rfl,rfl⟩
  intro k s
  exact ⟨changeParam e δ s,(base_field D e δ F h0 k s).trans
    (column_zero D e H k _).symm⟩

def positions (G : Three → Slot n → ℝ) (i : Fin n) (y : Three) :=
  Graver.Deletion.columnAt (G y) i

omit H in
theorem point_deriv {i : Fin n} (hs : DifferentiableAt ℝ G 0) :
    DifferentiableAt ℝ (positions G i) 0 ∧
      ∀ s, fderiv ℝ (positions G i) 0 s =
        ![xyz (fderiv ℝ G 0 s) i 0,xyz (fderiv ℝ G 0 s) i 1,xyz (fderiv ℝ G 0 s) i 2,0] := by
  let f : Fin 4 → Three →L[ℝ] ℝ :=
    ![(Equation.proj (i,0)).comp (fderiv ℝ G 0),
      (Equation.proj (i,1)).comp (fderiv ℝ G 0),
      (Equation.proj (i,2)).comp (fderiv ℝ G 0),0]
  have h : HasFDerivAt (positions G i) (ContinuousLinearMap.pi f) 0 := by
    apply hasFDerivAt_pi.mpr
    intro k
    fin_cases k
    · exact (Equation.proj (i,0)).hasFDerivAt.comp _ hs.hasFDerivAt
    · exact (Equation.proj (i,1)).hasFDerivAt.comp _ hs.hasFDerivAt
    · exact (Equation.proj (i,2)).hasFDerivAt.comp _ hs.hasFDerivAt
    · exact hasFDerivAt_const _ _
  refine ⟨h.differentiableAt,fun s => ?_⟩
  rw [h.fderiv]
  funext k
  fin_cases k <;> rfl

theorem physical (i : Fin n) :
    PhysicalPoint T (D.position i) (fun s => (D.testRow e i).flip s) 0 (positions G i) := by
  obtain ⟨hs,hd⟩ := point_deriv (i:=i) (H.smooth.differentiableAt (by norm_num))
  refine ⟨?_,hs,?_⟩
  · rw [positions,H.start]
    exact shifted_point (H.valid i)
  · intro s
    rw [hd,H.derivative,push_xyz]
    change _ = spatialPart (velocity T (D.position i)
      (((test e i).flip s).comp D.L.toLinearMap))
    rw [← cov_test e i s]
    rfl

theorem physical_anchor (k : Fin 4) :
    PhysicalPoint T (basisFrame k) (fun s => D.normalized e s (basisFrame k)) 0
      (positions G (D.a k)) := by
  have h : D.position (D.a k) = basisFrame k := by
    rw [Anchors.position,← D.cols,D.L.symm_apply_apply]
  simpa only [D.at_label,h] using physical D e H (D.a k)

include C δ in
theorem raw_chart (gen : AlgebraicIndependent ℚ z) :
    ∃ R : Persistence.Chart C (Slot n), Nonempty (RawChart T R) := by
  obtain ⟨R,x,f,E⟩ := lifted_chart D e δ C H gen
  let F := original D T G
  refine ⟨R,⟨⟨positions G i,positions G j,(fun y k => positions G (D.a k) y),
    positions F i,positions F j,(fun y k => positions F (D.a k) y),
    ?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [x]; exact physical D e H i
  · rw [x]; exact physical D e H j
  · rw [x]; exact physical_anchor D e H
  · rw [x,f]; exact (label_reg (F:=F) (slots i)).point
  · rw [x,f]; exact (label_reg (F:=F) (slots j)).point
  · rw [x,f]; exact fun k => (label_reg (F:=F) (slots (D.a k))).point
  · rw [x]
    filter_upwards [near_allowed D e H] with y hy
    have w : R.lifted.w y = dual D.L (R.w y) := by
      change R.E y (R.w y) = _
      rw [E]
    have r : R.lifted.r y = dual D.L (R.b y) := by
      change R.E y (R.b y) = _
      rw [E]
    rw [w,r]
    exact graph_match D T H.valid (G y) hy i j (R.w y) (R.b y)

omit H

theorem transformed_exists (gen : AlgebraicIndependent ℚ z)
    (h : allowed (T.trans D.L) z)
    (hn : (mat δ (chartPoint (T.trans D.L) z)).det ≠ 0) :
    ∃ G : Three → Slot n → ℝ, Transformed D e T G := by
  let W := (push (T.trans D.L) z).comp
    ((pinnedKernel (equations (U.erase v) X (without B v)) z).subtype.comp e.toLinearMap)
  obtain ⟨F,h0,hs,hd,all⟩ := chart δ gen hn W (fun t => push_mem h (e t).property)
  exact ⟨F,h,h0,hs,hd,all⟩

include δ in
theorem raw_transport (gen : AlgebraicIndependent ℚ z) :
    RawTransport (Slot n) C := by
  refine ⟨D.L.symm,first_scale D.L (xyz z i),first_scale D.L (xyz z j),?_,?_⟩
  · intro k
    rw [scale,LinearEquiv.symm_symm,D.cols]
    exact one_ne_zero
  · intro q _
    filter_upwards [conjugate_near δ D.L q] with t ht
    intro u
    obtain ⟨F,hF⟩ := transformed_exists D e δ (T := shifted D.L.symm q t u)
      gen (ht u).1 (ht u).2
    exact raw_chart D e δ C hF gen

theorem graph_charts (gen : AlgebraicIndependent ℚ z) (i j : Fin n) :
    D.MovingCharts e i j := by
  have dim : Module.finrank ℝ (SpaceAt z (U.erase v) X (without B v)) = 3 := by
    rw [← e.finrank_eq]
    simp [Three]
  obtain ⟨δ⟩ := select_system (equations (U.erase v) X (without B v)) z dim
  exact moving_charts D e gen i j (fun _ _ C => (raw_transport D e δ C gen).transport)

end Graver.Deletion.Coprime.Pinned

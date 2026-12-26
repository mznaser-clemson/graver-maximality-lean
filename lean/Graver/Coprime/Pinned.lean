import Graver.Bridge.PlacementLoss

/-! # Smooth pinned charts after a change of coordinates

Select the rows once, at a generic placement. The three free columns
of the adjugate satisfy every pinned equation as polynomial identities.
Consequently the selected equations suffice for tangent vectors at
any placement with the same pivot, including nongeneric placements.
-/
noncomputable section
namespace Graver.Deletion.Coprime.Pinned
open Common Graver.Divisor Matrix MvPolynomial Filter Topology
variable {σ α : Type*} [Fintype σ] [DecidableEq σ] {C : α → Equation σ}
  {p : Space σ} (d : Selection C p)

abbrev mat (z : Space σ) := atPoint (jacobian d.S) z

def raw (z : Space σ) : Three →ₗ[ℝ] Space σ :=
  (mat d z).adjugate.mulVecLin.comp (freeSlots d.u).toLinearMap

theorem raw_apply (z : Space σ) (s : Three) :
    raw d z s = (mat d z).adjugate *ᵥ (freeSlots d.u s) := rfl

theorem raw_unit (z : Space σ) (i : Fin 3) (j : σ) :
    raw d z (Pi.single i 1) j = aeval z ((jacobian d.S).adjugate j (d.u i)) := by
  rw [raw_apply,freeSlots_unit,mulVec_single_one,mat,atPoint,← AlgHom.map_adjugate]
  rfl

theorem raw_regular (F : Three → Space σ) : RegularMap F 0 (fun y => raw d (F y)) := by
  intro i j
  exact ⟨(jacobian d.S).adjugate j (d.u i),1,
    Eventually.of_forall fun y => by simp [raw_unit]⟩

theorem raw_base (s : Three) :
    raw d p s = (mat d p).det • (d.frame s).val := by
  rw [raw_apply,← d.frame_eq]
  change (mat d p).adjugate *ᵥ ((mat d p) *ᵥ _) = _
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec]

theorem eval_row (E : Equation σ) (w : σ → MvPolynomial σ ℚ) (z : Space σ) :
    aeval z (∑ j, E.row j * w j) = E.linear z (fun j => aeval z (w j)) := by
  classical
  let v : Space σ := fun j => aeval z (w j)
  have eq : ∑ j, v j • (Pi.single j 1 : Space σ) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change _ = E.linear z v
  nth_rw 1 [← eq]
  simp only [map_sum,map_mul,Equation.row_eval,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem raw_mem (gen : AlgebraicIndependent ℚ p) (z : Space σ) (s : Three) :
    raw d z s ∈ pinnedKernel C z := by
  have unit (i : Fin 3) : raw d z (Pi.single i 1) ∈ pinnedKernel C z := by
    let w := fun j => (jacobian d.S).adjugate j (d.u i)
    have eq (x : Space σ) : (fun j => aeval x (w j)) = raw d x (Pi.single i 1) :=
      funext fun j => (raw_unit d x i j).symm
    intro k
    have idn : ∑ j, (C k).row j * w j = 0 := by
      apply gen.eq_zero_of_aeval_eq_zero
      rw [eval_row,eq,raw_base,map_smul,(mem_pinnedKernel.mp (d.frame _).property) k,smul_zero]
    rw [← eq,← eval_row,idn,map_zero]
  have eq : ∑ j, s j • (Pi.single j (1 : ℝ) : Three) = s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← eq,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (unit j)

def read (z w : Space σ) : Three :=
  (mat d z).det⁻¹ • (fun i => (mat d z *ᵥ w) (d.u i))

theorem read_raw {z : Space σ} (hn : (mat d z).det ≠ 0) (s : Three) :
    read d z (raw d z s) = s := by
  unfold read
  rw [raw_apply,mulVec_mulVec,mul_adjugate,smul_mulVec_assoc,one_mulVec]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,d.free_apply,inv_mul_cancel_left₀ hn]

theorem raw_read {z w : Space σ} (hn : (mat d z).det ≠ 0)
    (h : ∀ j, j ∉ Set.range d.u → (mat d z *ᵥ w) j = 0) :
    raw d z (read d z w) = w := by
  have he : freeSlots d.u (fun i => (mat d z *ᵥ w) (d.u i)) = mat d z *ᵥ w := by
    funext j
    by_cases hm : j ∈ Set.range d.u
    · obtain ⟨i,rfl⟩ := hm
      exact d.free_apply _ i
    · rw [d.free_outside _ j hm,h j hm]
  rw [read,map_smul,raw_apply,he,mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,
    one_mulVec,inv_smul_smul₀ hn]

theorem raw_read_mem {z w : Space σ} (hn : (mat d z).det ≠ 0)
    (h : w ∈ pinnedKernel C z) : raw d z (read d z w) = w := by
  apply raw_read d hn
  intro j hj
  obtain ⟨i,hi⟩ := d.old j hj
  rw [mat,apply_system,hi]
  exact h i

theorem open_pivot {z : Space σ} (hn : (mat d z).det ≠ 0) :
    ∀ᶠ y in 𝓝 z, (mat d y).det ≠ 0 := by
  have cont (q : MvPolynomial σ ℚ) : Continuous (fun y : Space σ => aeval y q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp only [aeval_C]; exact continuous_const
    | add _ _ h k => simp only [map_add]; exact h.add k
    | mul_X _ i h => simp only [map_mul,aeval_X]; exact h.mul (continuous_apply i)
  have c : Continuous (fun y => (mat d y).det) := by
    simpa only [AlgHom.map_det] using cont (jacobian d.S).det
  exact c.continuousAt.eventually_ne hn

/-- The chart at z is parametrized by a prescribed family of motions.
The algebraic independence is required at p only. -/
theorem chart (gen : AlgebraicIndependent ℚ p) {z : Space σ}
    (hn : (mat d z).det ≠ 0) (W : Three →ₗ[ℝ] Space σ)
    (valid : ∀ s, W s ∈ pinnedKernel C z) :
    ∃ F : Three → Space σ, F 0 = z ∧ ContDiffAt ℝ 2 F 0 ∧
      (∀ t, fderiv ℝ F 0 t = W t) ∧
      ∀ᶠ y in 𝓝 (0 : Three), ∀ t, fderiv ℝ F y t ∈ pinnedKernel C (F y) := by
  let L := (differential (jacobian d.S) z).comp W.toContinuousLinearMap
  have e (s : Three) : L s = mat d z *ᵥ W s := rfl
  obtain ⟨F,h0,hs,he⟩ := chart_inverse (constraints d.S) z (jacobian d.S) L
    (smooth_constraints d.S).contDiffAt (derivative_constraints d.S z) hn
  have deriv := chart_equation h0 hs
    (Eventually.of_forall (derivative_constraints d.S)) he
  refine ⟨F,h0,hs,?_,?_⟩
  · intro s
    have eq := deriv.self_of_nhds s
    rw [h0,e] at eq
    exact (mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))) eq
  · have tend : Tendsto F (𝓝 0) (𝓝 z) := h0 ▸ hs.continuousAt.tendsto
    filter_upwards [tend.eventually (open_pivot d hn),deriv] with y hy dy
    intro t
    have missing : ∀ j, j ∉ Set.range d.u → (mat d (F y) *ᵥ fderiv ℝ F y t) j = 0 := by
      intro j hj
      obtain ⟨i,hi⟩ := d.old j hj
      rw [mat,dy,e,mat,apply_system,hi]
      exact valid t i
    exact raw_read d hy missing ▸ raw_mem d gen (F y) (read d (F y) (fderiv ℝ F y t))

open Spokes Placement Realization Anchors Persistence

variable {n : ℕ} {U X : Finset (Fin n)} {B : Family (Edge n)} {v : Fin n}

abbrev xyz (w : Slot n → ℝ) (i : Fin n) := selectSlots (slots i) w

def each (f : Three → Three) (w : Slot n → ℝ) (j : Slot n) : ℝ := f (xyz w j.1) j.2

theorem at_each (f : Three → Three) (w : Slot n → ℝ) (i : Fin n) :
    xyz (each f w) i = f (xyz w i) := rfl

def back (q z : Three) : Three :=
  ![q 0 * z 0,z 1 + q 1 * z 0,z 2 + q 2 * z 0]

def front (q z : Three) : Three :=
  ![z 0 / q 0,z 1 - q 1 * (z 0 / q 0),z 2 - q 2 * (z 0 / q 0)]

def unmoved (q u : Three) : Three :=
  ![(u 0 - q 1 * u 1 - q 2 * u 2) / q 0,u 1,u 2]

theorem back_front {q : Three} (hq : q 0 ≠ 0) (z : Three) :
    back q (front q z) = z := by
  funext i
  fin_cases i <;> simp [back,front]
  field_simp

theorem unmoved_moved {q : Three} (hq : q 0 ≠ 0) (u : Three) :
    unmoved q (moved q u) = u := by
  funext i
  fin_cases i <;> simp [unmoved,moved,dotProduct,Fin.sum_univ_three]
  field_simp
  ring

theorem moved_unmoved {q : Three} (hq : q 0 ≠ 0) (u : Three) :
    moved q (unmoved q u) = u := by
  funext i
  fin_cases i <;> simp [unmoved,moved,dotProduct,Fin.sum_univ_three]
  field_simp
  ring

theorem pairing_change (q a b u : Three) :
    (b-a) ⬝ᵥ moved q u = (back q b - back q a) ⬝ᵥ u := by
  simp [dotProduct,Fin.sum_univ_three,back,moved]
  ring

theorem transfer {z w z' w' : Slot n → ℝ}
    (fixed : ∀ i, xyz w i = 0 → xyz w' i = 0)
    (rates : ∀ i j k, (xyz z i - xyz z j) ⬝ᵥ xyz w k =
      (xyz z' i - xyz z' j) ⬝ᵥ xyz w' k)
    (hw : w ∈ pinnedKernel (equations U X B) z) :
    w' ∈ pinnedKernel (equations U X B) z' := by
  rintro ⟨j|e,h⟩
  · have f : xyz w j.1 = 0 := funext fun k => hw ⟨.inl (j.1,k),h⟩
    exact congrFun (fixed j.1 f) j.2
  · have he := hw ⟨.inr e,h⟩
    change (Equation.distance (slots e.val.1) (slots e.val.2)).linear z w = 0 at he
    change (Equation.distance (slots e.val.1) (slots e.val.2)).linear z' w' = 0
    rw [rate_formula] at he ⊢
    change 2 * ((xyz z e.val.1 - xyz z e.val.2) ⬝ᵥ
      (xyz w e.val.1 - xyz w e.val.2)) = 0 at he
    change 2 * ((xyz z' e.val.1 - xyz z' e.val.2) ⬝ᵥ
      (xyz w' e.val.1 - xyz w' e.val.2)) = 0
    rwa [dotProduct_sub,← rates,← rates,← dotProduct_sub]

theorem forward {q : Three} (hq : q 0 ≠ 0) {z w : Slot n → ℝ}
    (hw : w ∈ pinnedKernel (equations U X B) z) :
    each (moved q) w ∈ pinnedKernel (equations U X B) (each (front q) z) := by
  apply transfer _ _ hw
  · intro i hi
    rw [at_each,hi]
    simp [moved]
  · intro i j k
    rw [at_each,at_each,at_each,pairing_change,back_front hq,back_front hq]

theorem backward {q : Three} (hq : q 0 ≠ 0) {z w : Slot n → ℝ}
    (hw : w ∈ pinnedKernel (equations U X B) z) :
    each (unmoved q) w ∈ pinnedKernel (equations U X B) (each (back q) z) := by
  apply transfer _ _ hw
  · intro i hi
    rw [at_each,hi]
    simp [unmoved]
  · intro i j k
    rw [at_each,at_each,at_each,← pairing_change,moved_unmoved hq]

variable {z : Slot n → ℝ}

def velocities (q : Three) : Space (Slot n) →ₗ[ℝ] Space (Slot n) where
  toFun := each (moved q)
  map_add' := by
    intro a b
    funext j
    obtain ⟨i,k⟩ := j
    fin_cases k <;> simp [each,xyz,moved,dotProduct_add]
  map_smul' := by
    intro a b
    funext j
    obtain ⟨i,k⟩ := j
    fin_cases k <;> simp [each,xyz,moved,dotProduct_smul]

theorem back_each {q : Three} (hq : q 0 ≠ 0) (z : Slot n → ℝ) :
    each (back q) (each (front q) z) = z := by
  funext j
  exact congrFun (back_front hq (xyz z j.1)) j.2

theorem unmoved_each {q : Three} (hq : q 0 ≠ 0) (w : Slot n → ℝ) :
    each (unmoved q) (each (moved q) w) = w := by
  funext j
  exact congrFun (unmoved_moved hq (xyz w j.1)) j.2

theorem back_diff {F : Three → Slot n → ℝ} (h : DifferentiableAt ℝ F 0)
    (q : Three) (j : Slot n) :
    DifferentiableAt ℝ (fun y => each (back q) (F y) j) 0 := by
  obtain ⟨i,k⟩ := j
  have a (l) : DifferentiableAt ℝ (fun y => xyz (F y) i l) 0 :=
    differentiableAt_pi.mp h (i,l)
  fin_cases k <;> simp [each,back] <;> fun_prop

theorem near_front (q : Three) (z : Slot n → ℝ) :
    Tendsto (fun r : ℝ => each (front (![1,0,0] + r • q)) z) (𝓝 0) (𝓝 z) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨i,k⟩
  have c : ContinuousAt (fun r : ℝ => each (front (![1,0,0] + r • q)) z (i,k)) 0 := by
    fin_cases k <;> simp [each,front] <;> fun_prop (disch := simp)
  have e : each (front (![1,0,0] + (0:ℝ) • q)) z (i,k) = z (i,k) := by
    fin_cases k <;> simp [each,front] <;> rfl
  exact e ▸ c.tendsto

def motion (e : BasisAt z U X B) (i : Fin n) (t : Three) : Three :=
  xyz (e t).val i

theorem read_surj (δ : Selection (equations U X B) z) (e : BasisAt z U X B) :
    Function.Surjective (fun t => read δ z (e t).val) := by
  intro s
  obtain ⟨t,ht⟩ := e.surjective ((mat δ z).det • δ.frame s)
  refine ⟨t,?_⟩
  dsimp only
  rw [ht,Submodule.coe_smul_of_tower,← raw_base,read_raw δ δ.nonsingular]

theorem rate_chart (gen : AlgebraicIndependent ℚ z)
    (δ : Selection (equations U X B) z) (e : BasisAt z U X B) (i j : Fin n)
    (kill : ∀ t, (xyz z j - xyz z i) ⬝ᵥ motion e i t = 0)
    {q : Three} (hq : q 0 ≠ 0)
    (hn : (mat δ (each (front q) z)).det ≠ 0) :
    Nonempty (RateChart (Slot n) (motion e i) (motion e j) q) := by
  let W := (velocities q).comp
    ((pinnedKernel (equations U X B) z).subtype.comp e.toLinearMap)
  obtain ⟨F,h0,hs,df,all⟩ := chart δ gen hn W (fun s => forward hq (e s).property)
  have hF : DifferentiableAt ℝ F 0 := hs.differentiableAt (by norm_num)
  let G := fun y => each (back q) (F y)
  have g0 : G 0 = z := by rw [show G 0 = each (back q) (F 0) from rfl,h0,back_each hq]
  have generic : Generic G 0 := ⟨g0.symm ▸ gen,back_diff hF q⟩
  let U₀ := fun y => (selectSlots (slots i)).toLinearMap.comp (raw δ (G y))
  let E := fun y t => read δ (G y) (each (unmoved q) (fderiv ℝ F y t))
  have onto : Function.Surjective (E 0) := by
    intro s
    obtain ⟨t,ht⟩ := read_surj δ e s
    refine ⟨t,?_⟩
    unfold E
    rw [g0,df]
    change read δ z (each (unmoved q) (each (moved q) (e t).val)) = s
    rw [unmoved_each hq]
    exact ht
  have smooth (k) : ContDiffAt ℝ 2 (label F (slots k)) 0 :=
    (selectSlots (slots k)).contDiff.contDiffAt.comp _ hs
  have deriv (k t) : fderiv ℝ (label F (slots k)) 0 t = moved q (motion e k t) := by
    rw [label_deriv _ hF,ContinuousLinearMap.comp_apply,df]
    rfl
  refine ⟨⟨G,0,generic,label G (slots i),label G (slots j),U₀,
    label_reg _,label_reg _,fun a b => raw_regular δ G a (i,b),
    label F (slots i),label F (slots j),smooth i,(smooth j).differentiableAt (by norm_num),
    E,onto,?_,?_,deriv i,deriv j⟩⟩
  · have gt : Tendsto G (𝓝 0) (𝓝 z) := by
      rw [← g0]
      exact (differentiableAt_pi.mpr generic.smooth).continuousAt.tendsto
    filter_upwards [all,hs.eventually (by simp),gt.eventually (open_pivot δ δ.nonsingular)]
      with y valid hy nz
    intro t
    have hw := backward hq (valid t)
    have eq : raw δ (G y) (E y t) = each (unmoved q) (fderiv ℝ F y t) :=
      raw_read_mem δ nz hw
    rw [label_deriv _ (hy.differentiableAt (by norm_num)),ContinuousLinearMap.comp_apply]
    change (xyz (F y) j - xyz (F y) i) ⬝ᵥ xyz (fderiv ℝ F y t) i =
      (back q (xyz (F y) j) - back q (xyz (F y) i)) ⬝ᵥ xyz (raw δ (G y) (E y t)) i
    rw [eq,at_each,← pairing_change,moved_unmoved hq]
  · intro t
    rw [deriv]
    change (xyz (F 0) j - xyz (F 0) i) ⬝ᵥ moved q (motion e i t) = 0
    rw [h0,at_each,at_each,pairing_change,back_front hq,back_front hq]
    exact kill t

variable (D : Anchors z v) (e : BasisAfter z U X B v)

theorem evaluate (i : Fin n) (q : Three) (s : Motion) :
    (D.testRow e i).flip s (D.L.symm (Graver.Divisor.point q)) =
      (q - xyz z i) ⬝ᵥ motion e i s := by
  change test e i (D.L (D.L.symm _)) s = _
  rw [D.L.apply_symm_apply,test_homogeneous]
  simp [Graver.Divisor.point,dotProduct,Fin.sum_univ_three,motion,xyz,selectSlots,slots]

theorem motion_zero (i : Fin n) (s : Motion) :
    motion e i s = 0 ↔ (D.testRow e i).flip s = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro u
    change test e i (D.L u) s = 0
    rw [test_homogeneous]
    apply Finset.sum_eq_zero
    intro k _
    have zero : (e s).val (i,k) = 0 := congrFun h k
    rw [zero,mul_zero]
  · intro h
    have eq := evaluate D e i (motion e i s + xyz z i) s
    rw [h,LinearMap.zero_apply,add_sub_cancel_right] at eq
    exact dotProduct_self_eq_zero.mp eq.symm

theorem variation (gen : AlgebraicIndependent ℚ z) (i j : Fin n) :
    RationalVariation (Slot n) (D.testRow e i).flip (D.testRow e j).flip (D.position j) := by
  intro kill
  have zero (s : Three) : (xyz z j - xyz z i) ⬝ᵥ motion e i s = 0 :=
    (evaluate D e i (xyz z j) s).symm.trans (kill s)
  have dim : Module.finrank ℝ (SpaceAt z (U.erase v) X (without B v)) = 3 := by
    rw [← e.finrank_eq]
    simp [Three]
  obtain ⟨δ⟩ := select_system (equations (U.erase v) X (without B v)) z dim
  refine ⟨motion e i,motion e j,motion_zero D e i,motion_zero D e j,fun q => ?_⟩
  have c : ContinuousAt (fun r : ℝ => (![1,0,0]+r • q : Three) 0) 0 := by fun_prop
  filter_upwards [c.eventually_ne (y:=0) (by simp),
    (near_front q z).eventually (open_pivot δ δ.nonsingular)] with r nr dr
  exact rate_chart gen δ e i j zero nr dr

theorem anchor_variation (gen : AlgebraicIndependent ℚ z) (r t : Fin 4) :
    RationalVariation (Slot n) (fun s => D.normalized e s (Cross.basisFrame r))
      (fun s => D.normalized e s (Cross.basisFrame t)) (Cross.basisFrame t) := by
  have h : D.position (D.a t) = Cross.basisFrame t := by
    rw [Anchors.position,← D.cols,D.L.symm_apply_apply]
  simpa only [D.at_label,h] using variation D e gen (D.a r) (D.a t)

theorem outer_variation (gen : AlgebraicIndependent ℚ z) (r : Fin 4) (i : Fin n) :
    RationalVariation (Slot n) (fun s => D.normalized e s (Cross.basisFrame r))
      (D.testRow e i).flip (D.position i) := by
  simpa only [D.at_label] using variation D e gen (D.a r) i

theorem moving_charts (gen : AlgebraicIndependent ℚ z) (i j : Fin n)
    (paths : ∀ P Q (C : Coefficients (D.normalized e) (D.testRow e i) (D.testRow e j)
      (D.position i) (D.position j) P Q), Transport (Slot n) C) :
    D.MovingCharts e i j :=
  ⟨anchor_variation D e gen,fun r => outer_variation D e gen r i,paths⟩

end Graver.Deletion.Coprime.Pinned

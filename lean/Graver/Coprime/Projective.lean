import Graver.Coprime.Stationary

/-! # Fixed projective transformation on the four-anchor basis

The linear equivalence L maps the transformed coordinate space back to
the anchor basis. The chart paths themselves are taken in the transformed
coordinates. Only after differentiation do we use the metric formula. -/

noncomputable section
namespace Graver.Deletion.Coprime.Projective
open Cross Filter
open scoped Topology

abbrev Change := Vec ≃ₗ[ℝ] Vec

def scale (L : Change) (p : Vec) : ℝ := L.symm p 3

def point (L : Change) (p : Vec) := (scale L p)⁻¹ • L.symm p

def velocity (L : Change) (p : Vec) (f : Covector) : Covector :=
  (scale L p)⁻¹ • (f.comp L.toLinearMap)

theorem point_normalized (L : Change) (p : Vec) (hn : scale L p ≠ 0) :
    point L p 3 = 1 := inv_mul_cancel₀ hn

theorem pull_point (L : Change) (p : Vec) (hn : scale L p ≠ 0) :
    scale L p • L (point L p) = p := by
  rw [point,map_smul,L.apply_symm_apply,smul_inv_smul₀ hn]

theorem diagonal (L : Change) (p : Vec) (f : Covector) (h : f p = 0) :
    velocity L p f (point L p) = 0 := by
  simp [velocity,point,h]

theorem bars (L : Change) (p q : Vec) (f g : Covector) :
    velocity L p f (point L q) + velocity L q g (point L p) =
      ((scale L p)⁻¹ * (scale L q)⁻¹) * (f q + g p) := by
  simp [velocity,point]
  ring

/-- Position derivatives keep the first three velocity coordinates. -/
def spatialPart (f : Covector) : Vec :=
  ![f (basisFrame 0), f (basisFrame 1), f (basisFrame 2), 0]

def image (f : Covector) (x y z : Vec) : Vec := f x • x + f y • y + f z • z

theorem pull_velocity (L : Change) (p : Vec) (f : Covector) (hn : scale L p ≠ 0) :
    scale L p • L (spatialPart (velocity L p f)) =
      image f (L (basisFrame 0)) (L (basisFrame 1)) (L (basisFrame 2)) := by
  have eq (i : Fin 4) : scale L p * velocity L p f (basisFrame i) = f (L (basisFrame i)) := by
    simp [velocity,← mul_assoc,hn]
  change scale L p • L.toLinearMap (spatialPart (velocity L p f)) = _
  rw [expand L.toLinearMap]
  have a : ∀ g, spatialPart g 0 = g (basisFrame 0) := fun _ => rfl
  have b : ∀ g, spatialPart g 1 = g (basisFrame 1) := fun _ => rfl
  have c : ∀ g, spatialPart g 2 = g (basisFrame 2) := fun _ => rfl
  have d : ∀ g, spatialPart g 3 = 0 := fun _ => rfl
  simp only [Fin.sum_univ_four,a,b,c,d,zero_smul,add_zero,smul_add,
    smul_smul,eq,image,LinearEquiv.coe_coe]

/-- The positional derivative and the point value after a fixed pullback. -/
theorem pull_jet (L : Change) (p : Vec) (f : Covector) (hn : scale L p ≠ 0)
    {path : ℝ → Vec} (h : Jet path (point L p) (spatialPart (velocity L p f))) :
    Jet (fun t => scale L p • L (path t)) p
      (image f (L (basisFrame 0)) (L (basisFrame 1)) (L (basisFrame 2))) := by
  refine ⟨by simp only [h.1,pull_point L p hn],?_⟩
  rw [← pull_velocity L p f hn]
  have slot (x : Vec) (i : Fin 4) : (scale L p • L x) i =
      ∑ j, (scale L p * L (basisFrame j) i) * x j := by
    change (scale L p • L.toLinearMap x) i = _
    rw [expand L.toLinearMap x]
    simp [Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro i
  simp only [slot]
  exact HasDerivAt.sum (fun j _ => (h.2 j).const_mul (scale L p * L (basisFrame j) i))

/-- Vary the first inverse column by an arbitrary direction. -/
def shift (v : Vec) (t : ℝ) : Vec →ₗ[ℝ] Vec :=
  LinearMap.id + (LinearMap.proj 0).smulRight (t • v)

theorem shift_apply (v : Vec) (t : ℝ) (x : Vec) :
    shift v t x = x + x 0 • (t • v) := rfl

def shifted (L : Change) (q : Vec) (t : ℝ) (ht : 1 + t * (L.symm q) 0 ≠ 0) : Change :=
  let v := L.symm q
  let T : Change := {
    toLinearMap := shift v t
    invFun := fun y => y - (y 0 / (1+t*v 0)) • (t • v)
    left_inv := by
      intro x
      change shift v t x - (shift v t x 0 / (1+t*v 0)) • (t • v) = x
      have h : shift v t x 0 = x 0 * (1+t*v 0) := by
        simp [shift_apply]
        ring
      rw [h,mul_div_cancel_right₀ _ ht,shift_apply,add_sub_cancel_right]
    right_inv := by
      intro y
      let x := y - (y 0 / (1+t*v 0)) • (t • v)
      have hh : 1+t*v 0 ≠ 0 := ht
      have h : x 0 = y 0 / (1+t*v 0) := by
        simp [x]
        field_simp
        ring
      change shift v t x = y
      rw [shift_apply,h]
      exact sub_add_cancel _ _ }
  T.trans L

theorem shifted_apply (L : Change) (q : Vec) (t : ℝ) (ht : 1 + t * (L.symm q) 0 ≠ 0)
    (x : Vec) : shifted L q t ht x = L x + x 0 • (t • q) := by
  change L (shift (L.symm q) t x) = _
  rw [shift_apply,map_add,map_smul,map_smul,L.apply_symm_apply]

theorem shifted_scale (L : Change) (q : Vec) (t : ℝ) (ht : 1 + t * (L.symm q) 0 ≠ 0)
    (x : Vec) : scale (shifted L q t ht) x = scale L x -
      ((L.symm x) 0 / (1+t*(L.symm q) 0)) * (t * (L.symm q) 3) := rfl

/-- Finitely many points remain normalizable while the first inverse
column moves along a sufficiently short interval. -/
theorem nearby {ι : Type*} [Finite ι] (L : Change) (p : ι → Vec)
    (hn : ∀ i, scale L (p i) ≠ 0) (q : Vec) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ T : Change,
      T (basisFrame 0) = L (basisFrame 0) + t • q ∧
      T (basisFrame 1) = L (basisFrame 1) ∧
      T (basisFrame 2) = L (basisFrame 2) ∧
      (∀ i, scale T (p i) ≠ 0) := by
  have cont : ContinuousAt (fun t : ℝ => 1+t*(L.symm q) 0) 0 := by fun_prop
  have open₀ := cont.eventually_ne (y := 0) (by simp)
  have open₁ : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, scale L (p i) -
      ((L.symm (p i)) 0 / (1+t*(L.symm q) 0)) * (t * (L.symm q) 3) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    have c : ContinuousAt (fun t : ℝ => scale L (p i) -
      ((L.symm (p i)) 0 / (1+t*(L.symm q) 0)) * (t * (L.symm q) 3)) 0 := by
      fun_prop (disch := simp)
    exact c.eventually_ne (by simpa using hn i)
  filter_upwards [open₀,open₁] with t ht h
  refine ⟨shifted L q t ht,?_,?_,?_,fun i => ?_⟩
  · simp [shifted_apply,basisFrame]
  · simp [shifted_apply,basisFrame]
  · rw [shifted_apply,show basisFrame 2 0 = 0 by simp [basisFrame], zero_smul,add_zero]
  · rw [shifted_scale]
    exact h i

/-- A pullback of one physical position path, before normalization in
the original anchor coordinates. -/
def pulled (L : Change) (p : Vec) (path : ℝ → Vec) : ℝ → Vec :=
  fun t => scale L p • L (path t)

theorem pull_data (L : Change) (c d : Vec) (f g : Covector) (a : Fin 4 → Covector)
    (hc : scale L c ≠ 0) (hd : scale L d ≠ 0) (ha : ∀ i, scale L (basisFrame i) ≠ 0)
    (x y : ℝ → Vec) (z : Fin 4 → ℝ → Vec)
    (jx : Jet x (point L c) (spatialPart (velocity L c f)))
    (jy : Jet y (point L d) (spatialPart (velocity L d g)))
    (jz : ∀ i, Jet (z i) (point L (basisFrame i))
      (spatialPart (velocity L (basisFrame i) (a i)))) :
    let D := metric f g a (L (basisFrame 0)) (L (basisFrame 1)) (L (basisFrame 2))
    Jet (pulled L c x) c D.1 ∧ Jet (pulled L d y) d D.2.1 ∧
      ∀ i, Jet (pulled L (basisFrame i) (z i)) (basisFrame i) (D.2.2 i) :=
  ⟨pull_jet _ _ _ hc jx, pull_jet _ _ _ hd jy, fun i => pull_jet _ _ _ (ha i) (jz i)⟩


variable {M : FieldMap} {A B : Test} {P Q : Covector} {c d : Vec}
    {D : Coefficients M A B c d P Q}

/-- The coordinate curves are in the moving pulled-back anchor frame.
The only prescribed positional derivatives are those on the transformed
physical chart. -/
def PhysicalPath (L : Change) (C : LiftedChart D) (s : Motion) :=
  ∃ (X Y : ℝ → Vec) (Z : Fin 4 → ℝ → Vec)
      (x y w r : ℝ → Vec) (u v : Vec),
    let F := fun t i => pulled L (basisFrame i) (Z i) t
    Jet X (point L c) (spatialPart (velocity L c (A.flip s))) ∧
    Jet Y (point L d) (spatialPart (velocity L d (B.flip s))) ∧
    (∀ i, Jet (Z i) (point L (basisFrame i))
      (spatialPart (velocity L (basisFrame i) (M s (basisFrame i))))) ∧
    Jet x c u ∧ Jet y d v ∧ Jet w (coordinates P) (C.L s) ∧
    Jet r (coordinates Q) (C.N s) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), Cross.position (F t) (x t) = pulled L c X t) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), Cross.position (F t) (y t) = pulled L d Y t) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ M' A' B' P' Q',
      Nonempty (Coefficients M' A' B' (x t) (y t) P' Q') ∧
      coordinates P' = project (F t) (w t) ∧ coordinates Q' = project (F t) (r t)

theorem jet_local {f g : ℝ → Vec} {x v : Vec} (h : Jet g x v) (eq : f =ᶠ[𝓝 0] g) :
    Jet f x v :=
  ⟨eq.self_of_nhds.trans h.1, fun i => (h.2 i).congr_of_eventuallyEq
    (eq.mono (fun _ e => congrFun e i))⟩

theorem PhysicalPath.moving {L : Change} {C : LiftedChart D} {s : Motion}
    (chart : PhysicalPath L C s)
    (hc : scale L c ≠ 0) (hd : scale L d ≠ 0) (ha : ∀ i, scale L (basisFrame i) ≠ 0) :
    MovingPath c d (coordinates P) (coordinates Q) (C.L s) (C.N s)
      (metric (A.flip s) (B.flip s) (fun i => M s (basisFrame i))
        (L (basisFrame 0)) (L (basisFrame 1)) (L (basisFrame 2))) := by
  obtain ⟨X,Y,Z,x,y,w,r,u,v,jX,jY,jZ,jx,jy,jw,jr,px,py,near⟩ := chart
  obtain ⟨h₁,h₂,h₃⟩ := pull_data L c d (A.flip s) (B.flip s)
    (fun i => M s (basisFrame i)) hc hd ha X Y Z jX jY jZ
  refine ⟨fun t i => pulled L (basisFrame i) (Z i) t,x,y,w,r,u,v,
    h₃,jx,jy,jw,jr,?_,?_,near⟩
  · exact jet_local h₁ px
  · exact jet_local h₂ py

/-- It suffices to construct physical chart paths in a neighborhood of
one admissible transformation. Perturbation is required only along the
first inverse column and only for directions in the annihilator plane. -/
def PhysicalTransport (D : Coefficients M A B c d P Q) :=
  ∃ L : Change, scale L c ≠ 0 ∧ scale L d ≠ 0 ∧ (∀ i, scale L (basisFrame i) ≠ 0) ∧
    ∀ q ∈ plane P Q, ∀ᶠ t : ℝ in 𝓝 0, ∀ ht,
      ∃ C : LiftedChart D, ∀ s, PhysicalPath (shifted L q t ht) C s

theorem PhysicalTransport.smooth (H : PhysicalTransport D) : SmoothTransport D := by
  obtain ⟨L,hc,hd,ha,near⟩ := H
  refine ⟨L (basisFrame 0), L (basisFrame 1), L (basisFrame 2),?_⟩
  intro q hq
  have cont : ContinuousAt (fun t : ℝ => 1+t*(L.symm q) 0) 0 := by fun_prop
  have open₀ := cont.eventually_ne (y := 0) (by simp)
  have slot (p : Vec) (h : scale L p ≠ 0) :
      ∀ᶠ t : ℝ in 𝓝 0, ∀ ht, scale (shifted L q t ht) p ≠ 0 := by
    have c : ContinuousAt (fun t : ℝ => scale L p -
        ((L.symm p) 0 / (1+t*(L.symm q) 0)) * (t * (L.symm q) 3)) 0 := by
      fun_prop (disch := simp)
    filter_upwards [c.eventually_ne (y := 0) (by simpa using h)] with t hne
    exact fun _ => hne
  have good := Filter.eventually_all.mpr fun i => slot (basisFrame i) (ha i)
  filter_upwards [open₀,slot c hc,slot d hd,good,near q hq] with t ht pc pd pa ch
  obtain ⟨C,paths⟩ := ch ht
  refine ⟨C,fun s => ?_⟩
  have h := (paths s).moving (pc ht) (pd ht) (fun i => pa i ht)
  simpa [shifted_apply,basisFrame] using h

theorem PhysicalTransport.transport (H : PhysicalTransport D) : Transported D :=
  H.smooth.transport

theorem common_divisor_of_physical_paths {G : Vec → Prop} {g : Vec → Motion}
    (R : Restored M A B G g) (H : SpatialFrameData M A B c d)
    (paths : ∀ P Q (D : Coefficients M A B c d P Q), PhysicalTransport D) :
    ∃ f, ¬ IsUnit f ∧ ∀ i j, f ∣ Minors.minor (polynomials A) (polynomials B) i j :=
  R.common_divisor H.frame (fun P Q D => (paths P Q D).transport)

end Graver.Deletion.Coprime.Projective


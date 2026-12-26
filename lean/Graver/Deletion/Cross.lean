import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.LeftRight

/-! # The last cross-ratio obstruction in the coprime branch of Proposition 6.1

Work in the four-anchor basis. Put Δᵢⱼ(c,d) = cᵢdⱼ - cⱼdᵢ.
The cross ratio used in the paper is Δ₀₂ Δ₁₃ / (Δ₀₃ Δ₁₂).
The two logarithmic differentials in c and d are linear forms.
Their joint kernel has codimension two and contains c. This formulation
does not need a projective chart with nonzero d-coordinates.
-/

namespace Graver.Deletion.Cross
open Module
variable {K : Type*} [Field K]
abbrev Four (K : Type*) := Fin 4 → K

/-- The determinant as a linear form in the first column. -/
def bracket (i j : Fin 4) (d : Four K) : Four K →ₗ[K] K where
  toFun c := c i * d j - c j * d i
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem bracket_apply (i j : Fin 4) (c d : Four K) :
    bracket i j d c = c i * d j - c j * d i := rfl

/-- Distinct projected points. -/
def Separated (c d : Four K) : Prop :=
  ∀ i j : Fin 4, i ≠ j → bracket i j d c ≠ 0

theorem Separated.symm {c d : Four K} (h : Separated c d) : Separated d c := by
  intro i j hij
  rw [bracket_apply, mul_comm (d i),mul_comm (d j)]
  exact sub_ne_zero.mpr (sub_ne_zero.mp (h i j hij)).symm

/-- Formal logarithmic derivative in the first argument. Swap c and d
to compute the derivative in the second argument. -/
def gradient (c d : Four K) : Four K →ₗ[K] K :=
  (bracket 0 2 d c)⁻¹ • bracket 0 2 d +
  (bracket 1 3 d c)⁻¹ • bracket 1 3 d -
  (bracket 0 3 d c)⁻¹ • bracket 0 3 d -
  (bracket 1 2 d c)⁻¹ • bracket 1 2 d

theorem gradient_base {c d : Four K} (h : Separated c d) : gradient c d c = 0 := by
  simp only [gradient, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, inv_mul_cancel₀ (h 0 2 (by decide)), inv_mul_cancel₀ (h 1 3 (by decide)),
    inv_mul_cancel₀ (h 0 3 (by decide)), inv_mul_cancel₀ (h 1 2 (by decide))]
  ring

theorem gradient_other (c d : Four K) : gradient d c c = 0 := by
  have hb : ∀ i j, bracket i j c c = 0 := by
    intro i j
    rw [bracket_apply, mul_comm, sub_self]
  simp only [gradient, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hb,
    smul_zero, zero_add, sub_zero]

private def e (K : Type*) [Field K] (i : Fin 4) : Four K := fun j => if j = i then 1 else 0

private theorem grad_zero {c d : Four K} (h : Separated c d) :
    gradient c d (e K 0) = d 0 * bracket 2 3 d c / (bracket 0 2 d c * bracket 0 3 d c) := by
  have h₁ := h 0 2 (by decide)
  have h₂ := h 0 3 (by decide)
  have g : gradient c d (e K 0) = (bracket 0 2 d c)⁻¹ * d 2 - (bracket 0 3 d c)⁻¹ * d 3 := by
    simp [gradient,e,bracket_apply]
  rw [g]
  field_simp
  simp only [bracket_apply]
  ring

private theorem grad_one {c d : Four K} (h : Separated c d) :
    gradient c d (e K 1) = -(d 1 * bracket 2 3 d c) / (bracket 1 3 d c * bracket 1 2 d c) := by
  have h₁ := h 1 3 (by decide)
  have h₂ := h 1 2 (by decide)
  have g : gradient c d (e K 1) = (bracket 1 3 d c)⁻¹ * d 3 - (bracket 1 2 d c)⁻¹ * d 2 := by
    simp [gradient,e,bracket_apply]
  rw [g]
  field_simp
  simp only [bracket_apply]
  ring

/-- The indicated two-column minor of the gradient matrix never vanishes. -/
theorem independent_gradients {c d : Four K} (h : Separated c d) :
    ∃ u v, gradient c d u * gradient d c v - gradient c d v * gradient d c u ≠ 0 := by
  refine ⟨e K 0, e K 1, ?_⟩
  have swap : ∀ i j, bracket i j c d = -bracket i j d c := by
    intro i j
    simp only [bracket_apply]
    ring
  have h₀ := h 0 2 (by decide)
  have h₁ := h 1 3 (by decide)
  have h₂ := h 0 3 (by decide)
  have h₃ := h 1 2 (by decide)
  rw [grad_zero h,grad_one h.symm,grad_one h,grad_zero h.symm]
  simp only [swap, neg_mul_neg, mul_neg, neg_neg]
  have e' : c 1 * d 0 - c 0 * d 1 ≠ 0 := h 1 0 (by decide)
  have nz := mul_ne_zero e' (pow_ne_zero 2 (h 2 3 (by decide)))
  field_simp
  convert (mul_ne_zero nz (mul_ne_zero (mul_ne_zero h₁ h₃) (mul_ne_zero h₀ h₂))) using 2
  ring

section Codimension
variable {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- Two independent linear constraints cut out exactly the specified
subspace when they annihilate it and it has codimension at most two. -/
theorem ker_eq (a b : U →ₗ[K] K) (P : Submodule K U)
    (hcodim : finrank K U ≤ finrank K P + 2)
    (hann : ∀ x ∈ P, a x = 0 ∧ b x = 0)
    (hi : ∃ u v, a u * b v - a v * b u ≠ 0) :
    P = LinearMap.ker (a.prod b) := by
  obtain ⟨u,v,h⟩ := hi
  have hs : Function.Surjective (a.prod b) := by
    rintro ⟨r,s⟩
    refine ⟨((r*b v - s*a v)/(a u*b v-a v*b u)) • u +
      ((s*a u - r*b u)/(a u*b v-a v*b u)) • v, ?_⟩
    apply Prod.ext <;>
      simp only [LinearMap.prod_apply, map_add,map_smul,smul_eq_mul] <;>
      field_simp <;> ring
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    change (a x,b x) = (0,0)
    rw [(hann x hx).1,(hann x hx).2]
  · have e := LinearMap.finrank_range_add_finrank_ker (a.prod b)
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod,
      Module.finrank_self] at e
    omega
end Codimension

/-- The independent projective variations used in the paper force
both position columns into D-perp. -/
theorem position_mem {c d : Four K} (h : Separated c d)
    (P : Submodule K (Four K))
    (hcodim : finrank K (Four K) ≤ finrank K P + 2)
    (hann : ∀ x ∈ P, gradient c d x = 0 ∧ gradient d c x = 0) :
    c ∈ P ∧ d ∈ P := by
  rw [ker_eq _ _ P hcodim hann (independent_gradients h)]
  constructor
  · change (gradient c d c,gradient d c c) = (0,0)
    rw [gradient_base h,gradient_other]
  · change (gradient c d d,gradient d c d) = (0,0)
    rw [gradient_base h.symm,gradient_other]


section Differentiation

/-- Determinantal cross ratio of the four ordered projected points. -/
noncomputable def ratio (c d : Four ℝ) : ℝ :=
  (bracket 0 2 d c * bracket 1 3 d c) / (bracket 0 3 d c * bracket 1 2 d c)

theorem ratio_ne_zero {c d : Four ℝ} (h : Separated c d) : ratio c d ≠ 0 :=
  div_ne_zero (mul_ne_zero (h _ _ (by decide)) (h _ _ (by decide)))
    (mul_ne_zero (h _ _ (by decide)) (h _ _ (by decide)))

variable {c d : ℝ → Four ℝ} {u v : Four ℝ}

private theorem bracket_rate
    (hc : ∀ i, HasDerivAt (fun t => c t i) (u i) 0)
    (hd : ∀ i, HasDerivAt (fun t => d t i) (v i) 0)
    (h : Separated (c 0) (d 0)) (i j : Fin 4) (hij : i ≠ j) :
    HasDerivAt (fun t => bracket i j (d t) (c t))
      (bracket i j (d 0) (c 0) *
        ((bracket i j (d 0) (c 0))⁻¹ * bracket i j (d 0) u +
         (bracket i j (c 0) (d 0))⁻¹ * bracket i j (c 0) v)) 0 := by
  apply (((hc i).mul (hd j)).sub ((hc j).mul (hd i))).congr_deriv
  have swap : bracket i j (c 0) (d 0) = -bracket i j (d 0) (c 0) := by
    simp only [bracket_apply]
    ring
  rw [swap, inv_neg, neg_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ (h i j hij),
    mul_neg, ← mul_assoc, mul_inv_cancel₀ (h i j hij)]
  simp only [bracket_apply]
  ring

private theorem mul_rate {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f (f 0 * a) 0) (hg : HasDerivAt g (g 0 * b) 0) :
    HasDerivAt (fun t => f t * g t) ((f 0 * g 0) * (a + b)) 0 := by
  apply (hf.mul hg).congr_deriv
  ring

private theorem div_rate {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f (f 0 * a) 0) (hg : HasDerivAt g (g 0 * b) 0)
    (hn : g 0 ≠ 0) :
    HasDerivAt (fun t => f t / g t) ((f 0 / g 0) * (a - b)) 0 := by
  apply (hf.div hg hn).congr_deriv
  field_simp
  ring

/-- Actual derivative of the cross ratio along arbitrary differentiable
coordinate paths in the four-anchor basis. -/
theorem ratio_derivative
    (hc : ∀ i, HasDerivAt (fun t => c t i) (u i) 0)
    (hd : ∀ i, HasDerivAt (fun t => d t i) (v i) 0)
    (h : Separated (c 0) (d 0)) :
    HasDerivAt (fun t => ratio (c t) (d t))
      (ratio (c 0) (d 0) * (gradient (c 0) (d 0) u + gradient (d 0) (c 0) v)) 0 := by
  have b := bracket_rate hc hd h
  apply (div_rate (mul_rate (b 0 2 (by decide)) (b 1 3 (by decide)))
    (mul_rate (b 0 3 (by decide)) (b 1 2 (by decide)))
    (mul_ne_zero (h 0 3 (by decide)) (h 1 2 (by decide)))).congr_deriv
  simp only [ratio, gradient, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- The derivative vanishes along a direction in the joint four-coordinate
parameter space. This is a statement about the scalar differential alone,
not about the direction being tangent to a realization manifold. -/
def Stationary (c d u v : Four ℝ) : Prop :=
  HasDerivAt (fun t : ℝ => ratio (c + t • u) (d + t • v)) 0 0

theorem stationary_iff {c d u v : Four ℝ} (h : Separated c d) :
    Stationary c d u v ↔ gradient c d u + gradient d c v = 0 := by
  have path : ∀ (a b : Four ℝ) i,
      HasDerivAt (fun t : ℝ => (a + t • b) i) (b i) 0 := by
    intro a b i
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (b i)).const_add (a i))
  have h' := ratio_derivative (c := fun t => c + t • u) (d := fun t => d + t • v)
    (path c u) (path d v) (by simpa)
  simp only [zero_smul,add_zero] at h'
  constructor
  · intro hs
    exact (mul_eq_zero.mp (h'.unique hs)).resolve_left (ratio_ne_zero h)
  · intro hs
    exact h'.congr_deriv (by rw [hs,mul_zero])

/-- The conclusion in the coprime case once the metric specialization
has supplied separately stationary directions throughout the plane. -/
theorem impossible {c d : Four ℝ} (h : Separated c d)
    (P : Submodule ℝ (Four ℝ))
    (hcodim : finrank ℝ (Four ℝ) ≤ finrank ℝ P + 2)
    (outside : c ∉ P)
    (stat : ∀ q ∈ P, Stationary c d q 0 ∧ Stationary c d 0 q) : False := by
  apply outside
  apply (position_mem h P hcodim ?_).1
  intro x hx
  simpa only [stationary_iff h, map_zero, zero_add, add_zero] using stat x hx

/-- A bilinear syzygy on a subspace with the first map injective there.
If the second map is not a constant multiple of the first, both scalar
forms vanish. Restricting first to ker g avoids any generic-pencil argument. -/
theorem syzygy {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (P : Submodule K V) (A B : V →ₗ[K] W) (f g : V →ₗ[K] K)
    (hinj : ∀ x ∈ P, A x = 0 → x = 0)
    (hvar : ∀ a : K, ∃ x ∈ P, B x ≠ a • A x)
    (he : ∀ x ∈ P, f x • A x + g x • B x = 0) :
    ∀ x ∈ P, f x = 0 ∧ g x = 0 := by
  have hk : ∀ x ∈ P, g x = 0 → f x = 0 := by
    intro x hx hg
    have h := he x hx
    rw [hg,zero_smul,add_zero] at h
    rcases smul_eq_zero.mp h with hf|ha
    · exact hf
    · rw [hinj x hx ha,map_zero]
  by_cases hz : ∀ z ∈ P, g z = 0
  · exact fun x hx => ⟨hk x hx (hz x hx),hz x hx⟩
  push_neg at hz
  obtain ⟨z,hz,hgz⟩ := hz
  have hp : ∀ y ∈ P, f y = g y * ((g z)⁻¹ * f z) := by
    intro y hy
    have h := hk _ (P.sub_mem hy (P.smul_mem (g y / g z) hz)) (by
      rw [map_sub,map_smul,smul_eq_mul, div_mul_cancel₀ _ hgz,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,div_eq_mul_inv,mul_assoc] at h
    exact sub_eq_zero.mp h
  let a := (g z)⁻¹ * f z
  have hb : ∀ y ∈ P, g y ≠ 0 → B y = (-a) • A y := by
    intro y hy hne
    have h := he y hy
    rw [hp y hy,mul_smul,← smul_add] at h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp h).resolve_left hne)
  obtain ⟨x,hx,hn⟩ := hvar (-a)
  by_cases hg : g x = 0
  · have h := hb (x+z) (P.add_mem hx hz) (by rw [map_add,hg,zero_add]; exact hgz)
    rw [map_add,map_add,smul_add,hb z hz hgz] at h
    exact (hn (add_right_cancel h)).elim
  · exact (hn (hb x hx hg)).elim

/-- Simultaneous rank-one metric variations suffice. Test-pencil rank
three excludes a constant relation on the plane by rank-nullity. -/
theorem impossible_pencil {S : Type*} [AddCommGroup S] [Module ℝ S]
    {c d : Four ℝ} (h : Separated c d)
    (P : Submodule ℝ (Four ℝ))
    (hcodim : finrank ℝ (Four ℝ) ≤ finrank ℝ P + 2)
    (outside : c ∉ P)
    (A B : Four ℝ →ₗ[ℝ] S →ₗ[ℝ] ℝ)
    (hinj : ∀ x ∈ P, A x = 0 → x = 0)
    (hpencil : ∀ a : ℝ, 3 ≤ finrank ℝ (LinearMap.range (B - a • A)))
    (stat : ∀ q ∈ P, ∀ s, Stationary c d (A q s • q) (B q s • q)) : False := by
  have hvar : ∀ a : ℝ, ∃ x ∈ P, B x ≠ a • A x := by
    intro a
    by_contra! hh
    have hi : P ≤ LinearMap.ker (B - a • A) := by
      intro x hx
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,hh x hx,sub_self]
    have h₁ := Submodule.finrank_mono hi
    have h₂ := (B - a • A).finrank_range_add_finrank_ker
    have h₃ := hpencil a
    omega
  apply outside
  apply (position_mem h P hcodim ?_).1
  apply syzygy P A B _ _ hinj hvar
  intro q hq
  ext s
  have e := (stationary_iff h).mp (stat q hq s)
  simp only [map_smul,smul_eq_mul] at e
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply]
  rw [mul_comm,mul_comm (gradient d c q)]
  exact e

end Differentiation
section Transport
open Filter Topology
abbrev Vec := Four ℝ
abbrev Frame := Fin 4 → Vec
abbrev Data := Vec × Vec × Frame

/-- Position of a moving label from its coefficients in the moving frame. -/
noncomputable def position (A : Frame) (x : Vec) : Vec :=
  fun j => ∑ i, x i * A i j

/-- The four projected coordinates of the anchor labels. -/
noncomputable def project (A : Frame) (p : Vec) : Vec :=
  fun i => ∑ j, p j * A i j

/-- A differentiable coordinate path with prescribed value and derivative. -/
def Jet (f : ℝ → Vec) (x u : Vec) : Prop :=
  f 0 = x ∧ ∀ i, HasDerivAt (fun t => f t i) (u i) 0

noncomputable def basisFrame : Frame := fun i j => if i = j then 1 else 0

/-- Existence of a path on the pulled-back transformed fiber, expressed
in the anchor basis at time zero. Individual homogeneous rescalings have
already been removed. The last two jets use a stationary dual basis. -/
def Realized (c d p b : Vec) (D : Data) : Prop :=
  ∃ (A : ℝ → Frame) (x y w r : ℝ → Vec) (u v : Vec),
    (∀ i, Jet (fun t => A t i) (basisFrame i) (D.2.2 i)) ∧
    Jet x c u ∧ Jet y d v ∧ Jet w p 0 ∧ Jet r b 0 ∧
    Jet (fun t => position (A t) (x t)) c D.1 ∧
    Jet (fun t => position (A t) (y t)) d D.2.1 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ratio (x t) (y t) =
      ratio (project (A t) (w t)) (project (A t) (r t))

private theorem coord_rate {A : ℝ → Frame} {x : ℝ → Vec} {W : Frame} {c u U : Vec}
    (hA : ∀ i, Jet (fun t => A t i) (basisFrame i) (W i))
    (hx : Jet x c u) (hU : Jet (fun t => position (A t) (x t)) c U) :
    u = U - position W c := by
  funext j
  have he : HasDerivAt (fun t => position (A t) (x t) j)
      (∑ i, (u i * A 0 i j + x 0 i * W i j)) 0 :=
    HasDerivAt.sum (A := fun i t => x t i * A t i j)
      (fun i _ => (hx.2 i).mul ((hA i).2 j))
  have h := he.unique (hU.2 j)
  have hb : ∀ i, A 0 i = basisFrame i := fun i => (hA i).1
  simp [Finset.sum_add_distrib,hb,hx.1,basisFrame] at h
  exact eq_sub_of_add_eq h

private theorem project_rate {A : ℝ → Frame} {w : ℝ → Vec} {W : Frame} {p : Vec}
    (hA : ∀ i, Jet (fun t => A t i) (basisFrame i) (W i))
    (hw : Jet w p 0) :
    Jet (fun t => project (A t) (w t)) p (project W p) := by
  constructor
  · funext i
    have hb : A 0 i = basisFrame i := (hA i).1
    simp [project,hb,hw.1,basisFrame]
  · intro i
    apply HasDerivAt.sum (A := fun j t => w t j * A t i j)
    intro j _
    simpa [hw.1] using (hw.2 j).mul ((hA i).2 j)

private theorem ratio_jet {x y : ℝ → Vec} {c d u v : Vec} (h : Separated c d)
    (hx : Jet x c u) (hy : Jet y d v) :
    HasDerivAt (fun t => ratio (x t) (y t))
      (ratio c d * (gradient c d u + gradient d c v)) 0 := by
  rw [← hx.1,← hy.1] at h ⊢
  exact ratio_derivative hx.2 hy.2 h

/-- Scalar differential of the cross-ratio identity in terms of all six
label velocities, including the motion of the four anchors. -/
noncomputable def differential (c d p b : Vec) : Data →ₗ[ℝ] ℝ where
  toFun D := ratio c d * (gradient c d (D.1 - position D.2.2 c) +
      gradient d c (D.2.1 - position D.2.2 d)) -
    ratio p b * (gradient p b (project D.2.2 p) + gradient b p (project D.2.2 b))
  map_add' D E := by
    have hu : ∀ x, position (D.2.2 + E.2.2) x = position D.2.2 x + position E.2.2 x := by
      intro x; funext i; simp [position,mul_add,Finset.sum_add_distrib]
    have hv : ∀ x, project (D.2.2 + E.2.2) x = project D.2.2 x + project E.2.2 x := by
      intro x; funext i; simp [project,mul_add,Finset.sum_add_distrib]
    simp only [Prod.fst_add,Prod.snd_add,hu,hv,map_sub,map_add]
    ring
  map_smul' a D := by
    have hu : ∀ x, position (a • D.2.2) x = a • position D.2.2 x := by
      intro x; funext i; simp [position,Finset.mul_sum,mul_left_comm]
    have hv : ∀ x, project (a • D.2.2) x = a • project D.2.2 x := by
      intro x; funext i; simp [project,Finset.mul_sum,mul_left_comm]
    simp only [Prod.smul_fst,Prod.smul_snd,hu,hv,map_sub,map_smul,smul_eq_mul,RingHom.id_apply]
    ring

theorem differential_zero {c d p b : Vec} {D : Data}
    (h : Separated c d) (hp : Separated p b) (hr : Realized c d p b D) :
    differential c d p b D = 0 := by
  obtain ⟨A,x,y,w,r,u,v,hA,hx,hy,hw,hr,hX,hY,he⟩ := hr
  have e := (ratio_jet h hx hy).unique
    ((ratio_jet hp (project_rate hA hw) (project_rate hA hr)).congr_of_eventuallyEq he)
  rw [coord_rate hA hx hX,coord_rate hA hy hY] at e
  exact sub_eq_zero.mpr e

abbrev Covector := Vec →ₗ[ℝ] ℝ

/-- Action of the rank-one metric qqᵀ on the six velocity covectors. -/
noncomputable def rankOne (f g : Covector) (A : Fin 4 → Covector) (q : Vec) : Data :=
  (f q • q, g q • q, fun i => A i q • q)

/-- Pullback by the first three columns x,y,z of the inverse projective
transformation, in the anchor basis. -/
noncomputable def metric (f g : Covector) (A : Fin 4 → Covector) (x y z : Vec) : Data :=
  rankOne f g A x + rankOne f g A y + rankOne f g A z

private theorem second_difference (f g : Covector) (A : Fin 4 → Covector)
    (x y z q : Vec) (t : ℝ) :
    metric f g A (x + t • q) y z + metric f g A (x + (-t) • q) y z -
      (2 : ℝ) • metric f g A x y z = (2*t^2) • rankOne f g A q := by
  ext <;> simp [metric,rankOne] <;> ring

/-- Instead of specializing a rational identity at a singular matrix,
vary the first inverse column in both directions. Its centered second
difference isolates the rank-one term exactly, using only nearby frames. -/
theorem extract_rank_one {c d p b : Vec} (h : Separated c d) (hp : Separated p b)
    (f g : Covector) (A : Fin 4 → Covector) (x y z q : Vec)
    (ha : ∀ i, A i q = 0)
    (hr : ∀ᶠ t : ℝ in 𝓝 0, Realized c d p b (metric f g A (x + t • q) y z)) :
    Stationary c d (f q • q) (g q • q) := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, Realized c d p b (metric f g A (x + (-t) • q) y z) :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.tendsto (0 : ℝ))).eventually hr
  obtain ⟨t,ht,h₁,h₂⟩ := (hr.and hn).exists_gt
  have h₀ : Realized c d p b (metric f g A x y z) := by simpa using hr.self_of_nhds
  have e := congrArg (differential c d p b) (second_difference f g A x y z q t)
  rw [map_sub,map_add,map_smul,map_smul,differential_zero h hp h₁,
    differential_zero h hp h₂,differential_zero h hp h₀,smul_zero,add_zero,sub_zero] at e
  have he := (smul_eq_zero.mp e.symm).resolve_left
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht.ne'))
  apply (stationary_iff h).mpr
  apply (mul_eq_zero.mp (show ratio c d *
    (gradient c d (f q • q) + gradient d c (g q • q)) = 0 from ?_)).resolve_left (ratio_ne_zero h)
  have hz : ∀ u, position (fun _ => 0) u = 0 := by
    intro u; funext i; simp [position]
  have hz' : ∀ u, project (fun _ => 0) u = 0 := by
    intro u; funext i; simp [project]
  simpa [differential,rankOne,ha,hz,hz'] using he

/-- The coprime-branch contradiction follows directly from nearby
transformed paths with stationary projected basis, the two test-rank
hypotheses and annihilation of the anchor velocity lines. -/
theorem impossible_transport {S : Type*} [AddCommGroup S] [Module ℝ S]
    {c d p b : Vec} (h : Separated c d) (hp : Separated p b)
    (P : Submodule ℝ Vec) (hcodim : finrank ℝ Vec ≤ finrank ℝ P + 2)
    (outside : c ∉ P)
    (A B : Vec →ₗ[ℝ] S →ₗ[ℝ] ℝ) (V : Fin 4 → S → Covector)
    (hinj : ∀ x ∈ P, A x = 0 → x = 0)
    (hpencil : ∀ a : ℝ, 3 ≤ finrank ℝ (LinearMap.range (B - a • A)))
    (ha : ∀ q ∈ P, ∀ s i, V i s q = 0)
    (x y z : Vec)
    (hr : ∀ q ∈ P, ∀ s, ∀ᶠ t : ℝ in 𝓝 0, Realized c d p b
      (metric (A.flip s) (B.flip s) (fun i => V i s) (x + t • q) y z)) : False := by
  apply impossible_pencil h P hcodim outside A B hinj hpencil
  intro q hq s
  exact extract_rank_one h hp (A.flip s) (B.flip s) (fun i => V i s)
    x y z q (ha q hq s) (hr q hq s)

end Transport
end Graver.Deletion.Cross

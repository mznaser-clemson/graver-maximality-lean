import Graver.Divisor.Recover
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Continuing rational identities from one generic placement -/
noncomputable section
namespace Graver.Divisor
open Matrix MvPolynomial Topology Filter Graver.Deletion.Common

variable {σ : Type*} {F : Three → σ → ℝ} {x : Three}

/-- A rational function of the ambient placement along a chart, regular
there. The chart itself need not be rational. -/
def Regular (F : Three → σ → ℝ) (x : Three) (f : Three → ℝ) : Prop :=
  ∃ p q : MvPolynomial σ ℚ, ∀ᶠ y in 𝓝 x,
    aeval (F y) q ≠ 0 ∧ f y * aeval (F y) q = aeval (F y) p

namespace Regular
variable {f g : Three → ℝ}

theorem constant (a : ℚ) : Regular F x (fun _ => (a : ℝ)) := by
  refine ⟨C a,1,Eventually.of_forall ?_⟩
  intro y; simp

theorem zero : Regular F x (fun _ => 0) := by simpa using constant (F:=F) (x:=x) 0
theorem one : Regular F x (fun _ => 1) := by simpa using constant (F:=F) (x:=x) 1

theorem coordinate (i : σ) : Regular F x (fun y => F y i) :=
  ⟨X i,1,Eventually.of_forall (by intro y; simp)⟩

theorem add (h : Regular F x f) (k : Regular F x g) :
    Regular F x (fun y => f y + g y) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨u,v,k⟩ := k
  refine ⟨p*v+u*q,q*v,?_⟩
  filter_upwards [h,k] with y hy ky
  simp only [map_mul,map_add,← hy.2,← ky.2]
  exact ⟨mul_ne_zero hy.1 ky.1,by ring⟩

theorem neg (h : Regular F x f) : Regular F x (fun y => -f y) := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨-p,q,?_⟩
  filter_upwards [h] with y hy
  exact ⟨hy.1,by rw [neg_mul,hy.2,map_neg]⟩

theorem sub (h : Regular F x f) (k : Regular F x g) :
    Regular F x (fun y => f y - g y) := h.add k.neg

theorem mul (h : Regular F x f) (k : Regular F x g) :
    Regular F x (fun y => f y * g y) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨u,v,k⟩ := k
  refine ⟨p*u,q*v,?_⟩
  filter_upwards [h,k] with y hy ky
  simp only [map_mul,← hy.2,← ky.2]
  exact ⟨mul_ne_zero hy.1 ky.1,by ring⟩

theorem sum {ι : Type*} (s : Finset ι) (f : Three → ι → ℝ)
    (h : ∀ i, Regular F x (fun y => f y i)) : Regular F x (fun y => ∑ i ∈ s, f y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (F:=F) (x:=x))
  | @insert i s hi ih => simpa [hi] using (h i).add ih

theorem propagate (h : Regular F x f) (k : Regular F x g)
    (gen : AlgebraicIndependent ℚ (F x)) (e : f x = g x) : f =ᶠ[𝓝 x] g := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨u,v,k⟩ := k
  have he : p*v = u*q := by
    apply gen
    rw [map_mul,map_mul,← h.self_of_nhds.2,← k.self_of_nhds.2,e]
    ring
  filter_upwards [h,k] with y hy ky
  have eh := congrArg (aeval (F y)) he
  rw [map_mul,map_mul,← hy.2,← ky.2] at eh
  apply mul_right_cancel₀ (mul_ne_zero hy.1 ky.1)
  rw [← mul_assoc,eh,mul_assoc,mul_comm (aeval (F y) v)]

theorem differentiable (h : Regular F x f)
    (hd : ∀ i, DifferentiableAt ℝ (fun y => F y i) x) : DifferentiableAt ℝ f x := by
  obtain ⟨p,q,h⟩ := h
  have poly (u : MvPolynomial σ ℚ) :
      DifferentiableAt ℝ (fun y => aeval (F y) u) x := by
    induction u using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul,aeval_X]; exact hp.mul (hd i)
  apply ((poly p).mul ((poly q).inv h.self_of_nhds.1)).congr_of_eventuallyEq
  filter_upwards [h] with y hy using (eq_div_iff hy.1).mpr hy.2 |>.trans (div_eq_mul_inv _ _)

end Regular

def RegularVec (F : Three → σ → ℝ) (x : Three) {ι : Type*} (v : Three → ι → ℝ) : Prop :=
  ∀ i, Regular F x (fun y => v y i)

namespace RegularVec
variable {ι : Type*} {v w : Three → ι → ℝ}

theorem add (h : RegularVec F x v) (k : RegularVec F x w) :
    RegularVec F x (fun y => v y + w y) := fun i => (h i).add (k i)

theorem neg (h : RegularVec F x v) :
    RegularVec F x (fun y => -v y) := fun i => (h i).neg

theorem sub (h : RegularVec F x v) (k : RegularVec F x w) :
    RegularVec F x (fun y => v y - w y) := fun i => (h i).sub (k i)

theorem smul {a : Three → ℝ} (h : Regular F x a) (k : RegularVec F x v) :
    RegularVec F x (fun y => a y • v y) := fun i => h.mul (k i)

theorem basis [DecidableEq ι] (i : ι) : RegularVec F x (fun _ => Pi.single i (1:ℝ)) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa using (Regular.one (F:=F) (x:=x))
  · simpa [Pi.single_eq_of_ne h] using (Regular.zero (F:=F) (x:=x))

theorem dot {u v : Three → Three} (hu : RegularVec F x u) (hv : RegularVec F x v) :
    Regular F x (fun y => u y ⬝ᵥ v y) :=
  Regular.sum Finset.univ (fun y i => u y i * v y i) (fun i => (hu i).mul (hv i))

theorem cross {u v : Three → Three} (h : RegularVec F x u) (k : RegularVec F x v) :
    RegularVec F x (fun y => u y ×₃ v y) := by
  intro i
  fin_cases i
  · exact ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
  · exact ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
  · exact ((h 0).mul (k 1)).sub ((h 1).mul (k 0))

theorem propagate [Finite ι] (h : RegularVec F x v) (k : RegularVec F x w)
    (gen : AlgebraicIndependent ℚ (F x)) (e : v x = w x) : v =ᶠ[𝓝 x] w := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i, v y i = w y i :=
    eventually_all.mpr fun i => (h i).propagate (k i) gen (congrFun e i)
  exact he.mono fun _ hy => funext hy

theorem differentiable [Fintype ι] (h : RegularVec F x v)
    (hd : ∀ i, DifferentiableAt ℝ (fun y => F y i) x) : DifferentiableAt ℝ v x :=
  differentiableAt_pi.mpr fun i => (h i).differentiable hd

theorem recovery {K : Three → (ι → ℝ) → Three}
    (hK : ∀ a : Three → ι → ℝ, RegularVec F x a →
      RegularVec F x (fun y => K y (a y)))
    {e f : ι → ℝ} {r : Three}
    (he : RegularVec F x (fun _ => e)) (hf : RegularVec F x (fun _ => f))
    (hr : RegularVec F x (fun _ => r)) (hv : RegularVec F x v) :
    RegularVec F x (fun y => recover (K y) e f r (v y)) := by
  have dp (u : ι → ℝ) (hu : RegularVec F x (fun _ => u))
      (w : Three → ι → ℝ) (hw : RegularVec F x w) :
      RegularVec F x (fun y => polar (K y) u (w y)) :=
    ((hK _ (hu.add hw)).sub (hK _ hu)).sub (hK _ hw)
  have ds (u : Three → Three) (hu : RegularVec F x u) :
      Regular F x (fun y => probe (K y) e r (u y)) :=
    hr.dot ((hK _ he).cross hu)
  have dw : Regular F x (fun y => weight (K y) e f r) := ds _ (dp _ he _ hf)
  have dw₂ : Regular F x (fun y => weight (K y) e f r ^ 2) := by
    simpa [pow_two] using dw.mul dw
  exact (smul dw₂ (dp _ he _ hv)).sub
    (smul ((dw.mul (ds _ (dp _ hf _ hv))).sub
      ((ds _ (hK _ hf)).mul (ds _ (dp _ he _ hv)))) (hK _ he))

end RegularVec

end Graver.Divisor

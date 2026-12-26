import Graver.Deletion.Signed
import Graver.Deletion.Cross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Coprime case of Proposition 6.1, in the four-anchor basis

The label i of an anchor is represented by basisFrame i. Positions and
velocities are in dual spaces. All velocity evaluations therefore commute
with changes of the four-anchor basis. -/

noncomputable section
namespace Graver.Deletion.Coprime
open Cross Common Module Submodule Matrix MvPolynomial
open scoped Topology

abbrev Motion := Three
abbrev Rate := Motion →ₗ[ℝ] ℝ
abbrev Test := Vec →ₗ[ℝ] Rate
abbrev FieldMap := Motion →ₗ[ℝ] Vec →ₗ[ℝ] Covector
abbrev Row := Signed.Row (Fin 4)

theorem expand {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Vec →ₗ[ℝ] E) (x : Vec) :
    f x = ∑ i, x i • f (basisFrame i) := by
  have eq : (∑ i, x i • basisFrame i) = x := by
    funext j
    simp [Finset.sum_apply,basisFrame]
  conv => lhs; rw [← eq]
  rw [map_sum]
  simp

theorem from_basis {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Vec →ₗ[ℝ] E) (h : ∀ i, f (basisFrame i) = 0) : f = 0 := by
  apply LinearMap.ext
  intro x
  rw [expand f x]
  simp [h]

def assemble (p : Vec) : Covector where
  toFun x := ∑ i, p i * x i
  map_add' := by intro x y; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intro a x; simp [Finset.mul_sum,mul_left_comm]

@[simp] theorem assemble_basis (p : Vec) (i : Fin 4) :
    assemble p (basisFrame i) = p i := by
  simp [assemble,basisFrame]

/-- The algebraic identity obtained in the coprime case. -/
def Factor (M : FieldMap) (A B : Test) (P Q : Covector) :=
  ∀ s x, M s x = A x s • P + B x s • Q

/-- Evaluate the four polynomial Cramer identities. The links to the
polynomial coefficients are explicit and use no division at evaluation. -/
theorem factor_of_minors (M : FieldMap) (A B : Test) (a b : Row) (t : Fin 4 → Row)
    (ha : ∀ i, (a i).IsHomogeneous 1) (hb : ∀ i, (b i).IsHomogeneous 1)
    (ht : ∀ l i, (t l i).IsHomogeneous 1)
    (hpivot : ∃ i j, Minors.minor a b i j ≠ 0)
    (hprim : ∀ r, (∀ i j, r ∣ Minors.minor a b i j) → IsUnit r)
    (hdet : ∀ l i j k, det ![![a i,a j,a k], ![b i,b j,b k],
      ![t l i,t l j,t l k]] = 0)
    (ea : ∀ z s, A z s = Signed.evaluate a z ⬝ᵥ s)
    (eb : ∀ z s, B z s = Signed.evaluate b z ⬝ᵥ s)
    (et : ∀ l z s, M s z (basisFrame l) = Signed.evaluate (t l) z ⬝ᵥ s) :
    ∃ P Q, Factor M A B P Q := by
  choose p q hw using fun l =>
    Minors.constant_combination a b (t l) ha hb (ht l) hpivot hprim (hdet l)
  refine ⟨assemble p,assemble q,?_⟩
  intro s z
  apply sub_eq_zero.mp
  apply from_basis
  intro l
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    assemble_basis,smul_eq_mul,et,ea,eb,Signed.evaluate,vec3_dotProduct,hw,
    map_add,map_mul,eval_C]
  ring

variable {M : FieldMap} {A B : Test} {P Q : Covector}

def Detect (M : FieldMap) := ∀ s, (∀ i, M s (basisFrame i) = 0) → s = 0

theorem factor_independent (f : Factor M A B P Q)
    {s : Motion} (hr : 3 ≤ finrank ℝ (LinearMap.range (M s + (M s).flip))) :
    LinearIndependent ℝ ![P,Q] := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro h
    change Q = 0 at h
    obtain ⟨x,hx⟩ := not_line_of_sym_rank _ hr P
    exact hx (A x s) (by rw [f,h,smul_zero,add_zero])
  · intro a h
    change a • Q = P at h
    obtain ⟨x,hx⟩ := not_line_of_sym_rank _ hr Q
    exact hx (A x s*a+B x s) (by rw [f,← h,smul_smul,add_smul])

theorem pair_unique (ind : LinearIndependent ℝ ![P,Q]) (u v : ℝ) (h : u • P + v • Q = 0) : u = 0 ∧ v = 0 := by
    have indep := linearIndependent_fin2.mp ind
    by_cases hu : u = 0
    · rw [hu,zero_smul,zero_add] at h
      exact ⟨hu,(smul_eq_zero.mp h).resolve_right indep.1⟩
    exfalso
    have eq : u • P = (-v) • Q := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
    apply indep.2 (u⁻¹ * -v)
    change (u⁻¹ * -v) • Q = P
    rw [MulAction.mul_smul,← eq,inv_smul_smul₀ hu]

theorem detect_of_kernel (f : Factor M A B P Q) (a b : Three) (z : Vec)
    (ea : ∀ s, A z s = a ⬝ᵥ s) (eb : ∀ s, B z s = b ⬝ᵥ s)
    (ind : LinearIndependent ℝ ![a,b])
    (g : Motion) (ga : a ⬝ᵥ g = 0) (gb : b ⬝ᵥ g = 0)
    (hr : 3 ≤ finrank ℝ (LinearMap.range (M g + (M g).flip))) : Detect M := by
  have unique := pair_unique (factor_independent f hr)
  intro s hs
  have hm := from_basis (M s) hs
  have eq := unique (A z s) (B z s) (by rw [← f,hm]; rfl)
  rw [ea,eb] at eq
  obtain ⟨x,hx⟩ := not_line_of_sym_rank _ hr 0
  have gn : g ≠ 0 := by
    intro hg
    exact hx 0 (by simp [hg])
  apply Classical.byContradiction
  intro sn
  have ne := crossProduct_ne_zero_iff_linearIndependent.mpr ind
  obtain ⟨u,hu,he⟩ := Signed.kernel_line a b s ne eq.1 eq.2 sn
  obtain ⟨v,_,ve⟩ := Signed.kernel_line a b g ne ga gb gn
  have prop : g = (v*u⁻¹) • s := by rw [he,ve,MulAction.mul_smul,inv_smul_smul₀ hu]
  exact hx 0 (by rw [prop,map_smul,hm]; simp)

def Active (M : FieldMap) (i : Fin 4) := ∃ s, M s (basisFrame i) ≠ 0

/-- Kernel inclusion from differentiated pinning, specialized to anchors. -/
def AnchorInclusion (M : FieldMap) :=
  ∀ i j, Active M i → (∀ s, M s (basisFrame i) (basisFrame j) = 0) →
    ∀ s, M s (basisFrame i) = 0 → M s (basisFrame j) = 0

/-- Only two scalar tests are needed at any one anchor. -/
theorem joint_null (r t : Rate) : ∃ s, s ≠ 0 ∧ r s = 0 ∧ t s = 0 := by
  by_contra! h
  have hi : Function.Injective (r.prod t) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro s hs
    apply Classical.byContradiction
    intro ne
    exact h s ne (congrArg Prod.fst hs) (congrArg Prod.snd hs)
  have dim := LinearMap.finrank_le_finrank_of_injective hi
  simp [Motion,Three] at dim

/-- Some moving anchor has nonzero projection onto the two-plane.
Otherwise the kernel of one moving anchor fixes all the others.
This avoids counting the stationary anchors separately. -/
theorem reference_anchor (f : Factor M A B P Q) (detect : Detect M)
    (diff : AnchorInclusion M) :
    ∃ i, Active M i ∧ (P (basisFrame i) ≠ 0 ∨ Q (basisFrame i) ≠ 0) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, Active M i := by
    by_contra! h
    have hz := detect (fun _ => 1) (by
      intro i
      exact Classical.byContradiction fun ne => h i ⟨_,ne⟩)
    exact one_ne_zero (congrFun hz 0)
  by_contra! bad
  obtain ⟨s,sn,ha,hb⟩ := joint_null (A (basisFrame i)) (B (basisFrame i))
  have iz : M s (basisFrame i) = 0 := by simp [f s,ha,hb]
  apply sn
  apply detect
  intro j
  by_cases act : Active M j
  · obtain ⟨p,q⟩ := bad j act
    apply diff i j hi _ s iz
    intro t
    simp [f t,p,q]
  · exact Classical.byContradiction fun ne => act ⟨s,ne⟩

/-- A functional killing the kernel of a nonzero functional is its scalar
multiple. The proof compares with a normalized point. -/
theorem proportional {u v : Rate} (un : u ≠ 0) (kill : ∀ s, u s = 0 → v s = 0) :
    ∃ a : ℝ, v = a • u := by
  obtain ⟨x,hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! h
    exact un (LinearMap.ext h)
  let y := (u x)⁻¹ • x
  have hy : u y = 1 := by simp [y,hx]
  refine ⟨v y,LinearMap.ext fun z => ?_⟩
  have hz := kill (z-u z • y) (by simp [hy])
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hz
  exact hz.trans (mul_comm _ _)

theorem diagonal_rank_one (f : Factor M A B P Q) (i : Fin 4)
    (proj : P (basisFrame i) ≠ 0 ∨ Q (basisFrame i) ≠ 0)
    (diag : ∀ s, M s (basisFrame i) (basisFrame i) = 0) :
    ∃ t : Rate, ∃ h k : ℝ, A (basisFrame i) = h • t ∧ B (basisFrame i) = k • t := by
  have eq (s : Motion) := diag s
  unfold Factor at f
  simp only [f,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at eq
  rcases proj with hp|hq
  · refine ⟨B (basisFrame i),-Q (basisFrame i)/P (basisFrame i),1,?_,by simp⟩
    apply LinearMap.ext
    intro s
    simp only [LinearMap.smul_apply,smul_eq_mul]
    field_simp
    linear_combination eq s
  · refine ⟨A (basisFrame i),1,-P (basisFrame i)/Q (basisFrame i),by simp,?_⟩
    apply LinearMap.ext
    intro s
    simp only [LinearMap.smul_apply,smul_eq_mul]
    field_simp
    linear_combination eq s

/-- Every anchor has rank at most one. Zero directions are normalized
to the zero functional for the subsequent argument on relations. -/
theorem rank_one_anchors (f : Factor M A B P Q)
    (ind : LinearIndependent ℝ ![P,Q]) (detect : Detect M)
    (diff : AnchorInclusion M)
    (diag : ∀ i s, M s (basisFrame i) (basisFrame i) = 0) :
    ∃ (t : Fin 4 → Rate) (h k : Vec), ∀ i,
      A (basisFrame i) = h i • t i ∧ B (basisFrame i) = k i • t i ∧
      (h i = 0 → k i = 0 → t i = 0) := by
  classical
  obtain ⟨a,ha,pa⟩ := reference_anchor f detect diff
  obtain ⟨u,l,r,ea,eb⟩ := diagonal_rank_one f a pa (diag a)
  have un : u ≠ 0 := by
    obtain ⟨s,hs⟩ := ha
    intro hz
    exact hs (by simp [f s,ea,eb,hz])
  have one (i : Fin 4) : ∃ t : Rate, ∃ h k : ℝ,
      A (basisFrame i) = h • t ∧ B (basisFrame i) = k • t ∧
      (h = 0 → k = 0 → t = 0) := by
    by_cases az : A (basisFrame i) = 0 ∧ B (basisFrame i) = 0
    · exact ⟨0,0,0,by simp [az]⟩
    obtain ⟨v,g,j,ag,bj⟩ : ∃ v : Rate, ∃ g j : ℝ,
        A (basisFrame i) = g • v ∧ B (basisFrame i) = j • v := by
      by_cases proj : P (basisFrame i) ≠ 0 ∨ Q (basisFrame i) ≠ 0
      · exact diagonal_rank_one f i proj (diag i)
      push_neg at proj
      have kills (s : Motion) (hs : u s = 0) :
          A (basisFrame i) s = 0 ∧ B (basisFrame i) s = 0 := by
        have z := diff a i ha (fun y => by simp [f y,proj]) s (by simp [f s,ea,eb,hs])
        rw [f] at z
        exact pair_unique ind _ _ z
      obtain ⟨g,hg⟩ := proportional un (fun s hs => (kills s hs).1)
      obtain ⟨j,hj⟩ := proportional un (fun s hs => (kills s hs).2)
      exact ⟨u,g,j,hg,hj⟩
    refine ⟨v,g,j,ag,bj,?_⟩
    intro gz jz
    exact False.elim (az (by simp [ag,bj,gz,jz]))
  choose t h k eq using one
  exact ⟨t,h,k,eq⟩


section Relations

def combine (t : Fin 4 → Rate) : Test where
  toFun x := ∑ i, x i • t i
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro a x; simp [Finset.smul_sum,smul_smul]

@[simp] theorem combine_basis (t : Fin 4 → Rate) (i : Fin 4) :
    combine t (basisFrame i) = t i := by
  simp [combine,basisFrame,ite_smul]

theorem full_rank_of_detect (T : Test)
    (detect : ∀ s, (∀ i, T (basisFrame i) s = 0) → s = 0) :
    finrank ℝ (LinearMap.range T) = 3 := by
  have ker : LinearMap.ker T.flip = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro s hs
    apply detect
    intro i
    exact LinearMap.congr_fun hs (basisFrame i)
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker T.flip)
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip,ker] at e
  simpa [Motion,Three] using e

theorem kernel_line (T : Test) (h : finrank ℝ (LinearMap.range T) = 3)
    (x : Vec) (nx : x ≠ 0) (hx : T x = 0) (y : Vec) (hy : T y = 0) :
    ∃ a : ℝ, a • x = y := by
  have sub : span ℝ {x} ≤ LinearMap.ker T :=
    span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hx))
  have ht := T.finrank_range_add_finrank_ker
  have dim : finrank ℝ Vec = 4 := by simp [Vec,Four]
  have eq := eq_of_le_of_finrank_eq sub (by rw [finrank_span_singleton nx]; omega)
  apply mem_span_singleton.mp
  rw [eq]
  exact hy

variable {c d h k : Vec} {t : Fin 4 → Rate}

theorem relation (T : Test) (p u : Vec)
    (evals : ∀ i, T (basisFrame i) = u i • t i) (diag : T p = 0) :
    combine t (fun i => p i * u i) = 0 := by
  rw [expand T p] at diag
  simp only [evals,smul_smul] at diag
  exact diag

theorem nonzero_relation (T : Test) (p u : Vec)
    (evals : ∀ i, T (basisFrame i) = u i • t i) (nz : T ≠ 0) (pn : ∀ i, p i ≠ 0) :
    (fun i => p i * u i) ≠ (0 : Vec) := by
  intro hz
  apply nz
  apply from_basis
  intro i
  have eq : p i * u i = 0 := congrFun hz i
  rw [evals,(mul_eq_zero.mp eq).resolve_left (pn i),zero_smul]

/-- Once the anchor images are one-dimensional, the four rate
functionals detect all motions. Their relations form one line. -/
theorem coefficient_data (f : Factor M A B P Q) (det : Detect M)
    (an : A ≠ 0) (bn : B ≠ 0) (ac : A c = 0) (bd : B d = 0)
    (cn : ∀ i, c i ≠ 0) (dn : ∀ i, d i ≠ 0)
    (ea : ∀ i, A (basisFrame i) = h i • t i)
    (eb : ∀ i, B (basisFrame i) = k i • t i)
    (norm : ∀ i, h i = 0 → k i = 0 → t i = 0) :
    ∃ r : ℝ, r ≠ 0 ∧ (∀ i, r*(c i*h i) = d i*k i) ∧
      (∀ i, h i ≠ 0) ∧ (∀ i, k i ≠ 0) ∧
      (∀ i, t i ≠ 0) ∧ finrank ℝ (LinearMap.range (combine t)) = 3 := by
  have rank : finrank ℝ (LinearMap.range (combine t)) = 3 := by
    apply full_rank_of_detect
    intro s hs
    simp only [combine_basis] at hs
    apply det s
    intro i
    simp [f s,ea,eb,hs]
  have ha := relation A c h ea ac
  have hb := relation B d k eb bd
  have na := nonzero_relation A c h ea an cn
  have nb := nonzero_relation B d k eb bn dn
  obtain ⟨r,er⟩ := kernel_line _ rank _ na ha _ hb
  have spec (i : Fin 4) : r*(c i*h i) = d i*k i := congrFun er i
  have rn : r ≠ 0 := by
    intro hz
    apply nb
    rw [← er,hz,zero_smul]
  have hn (i : Fin 4) : h i ≠ 0 := by
    intro hi
    have p := spec i
    rw [hi,mul_zero,mul_zero] at p
    have ki := (mul_eq_zero.mp p.symm).resolve_left (dn i)
    have ti := norm i hi ki
    obtain ⟨u,hu⟩ := kernel_line _ rank _ na ha (basisFrame i) (by simp [ti])
    have he : u * (c i * h i) = 1 := by simpa [basisFrame] using congrFun hu i
    simp [hi] at he
  have kn (i : Fin 4) : k i ≠ 0 := by
    intro ki
    have p := spec i
    rw [ki,mul_zero] at p
    exact mul_ne_zero rn (mul_ne_zero (cn i) (hn i)) p
  have tn (i : Fin 4) : t i ≠ 0 := by
    intro ti
    obtain ⟨u,hu⟩ := kernel_line _ rank _ na ha (basisFrame i) (by simp [ti])
    have un : u ≠ 0 := by
      intro uz
      simp [uz,basisFrame] at hu
      have eq := congrFun hu i
      simp [basisFrame] at eq
    obtain ⟨j,ne⟩ : ∃ j : Fin 4, i ≠ j := by
      exact (by decide : ∀ i : Fin 4, ∃ j : Fin 4, i ≠ j) i
    have hj : u * (c j * h j) = 0 := by simpa [basisFrame,ne] using congrFun hu j
    exact mul_ne_zero un (mul_ne_zero (cn j) (hn j)) hj
  exact ⟨r,rn,spec,hn,kn,tn,rank⟩

end Relations


/-- Restricted consequences of the geometric inputs, in a fixed anchor
basis. The differential inclusion is needed for anchors and position c. -/
structure Geometry (M : FieldMap) (A B : Test) (c d : Vec) : Prop where
  diag : ∀ i s, M s (basisFrame i) (basisFrame i) = 0
  diff : AnchorInclusion M
  testDiff : ∀ i, Active M i → (∀ s, M s (basisFrame i) c = 0) →
    ∀ s, M s (basisFrame i) = 0 → A.flip s = 0
  ac : A c = 0
  bd : B d = 0
  cn : ∀ i, c i ≠ 0
  dn : ∀ i, d i ≠ 0
  sep : Separated c d

structure Coefficients (M : FieldMap) (A B : Test) (c d : Vec) (P Q : Covector) where
  geo : Geometry M A B c d
  fac : Factor M A B P Q
  ind : LinearIndependent ℝ ![P,Q]
  det : Detect M
  t : Fin 4 → Rate
  h : Vec
  k : Vec
  r : ℝ
  ea : ∀ i, A (basisFrame i) = h i • t i
  eb : ∀ i, B (basisFrame i) = k i • t i
  rn : r ≠ 0
  spec : ∀ i, r*(c i*h i) = d i*k i
  hn : ∀ i, h i ≠ 0
  kn : ∀ i, k i ≠ 0
  tn : ∀ i, t i ≠ 0

variable {c d : Vec}

theorem coefficients (geo : Geometry M A B c d) (f : Factor M A B P Q)
    (ind : LinearIndependent ℝ ![P,Q]) (detect : Detect M)
    (an : A ≠ 0) (bn : B ≠ 0) : Nonempty (Coefficients M A B c d P Q) := by
  obtain ⟨t,h,k,eq⟩ := rank_one_anchors f ind detect geo.diff geo.diag
  have ea := fun i => (eq i).1
  have eb := fun i => (eq i).2.1
  obtain ⟨r,rn,spec,hn,kn,tn,_⟩ :=
    coefficient_data f detect an bn geo.ac geo.bd geo.cn geo.dn ea eb (fun i => (eq i).2.2)
  exact ⟨⟨geo,f,ind,detect,t,h,k,r,ea,eb,rn,spec,hn,kn,tn⟩⟩

namespace Coefficients
variable (D : Coefficients M A B c d P Q)

include D

theorem separates (s : Motion) (h : ∀ i, D.t i s = 0) : s = 0 := by
  apply D.det
  intro i
  simp [D.fac s,D.ea,D.eb,h]

theorem full (s : Motion) (h : ∀ i, A (basisFrame i) s = 0) : s = 0 := by
  apply D.separates
  intro i
  have p := h i
  rw [D.ea,LinearMap.smul_apply,smul_eq_mul] at p
  exact (mul_eq_zero.mp p).resolve_left (D.hn i)

/-- At most one direction drops out of any pencil member. -/
theorem single_zero (a : ℝ) (i j : Fin 4)
    (hi : D.k i - a*D.h i = 0) (hj : D.k j - a*D.h j = 0) : i = j := by
  have test (l : Fin 4) (hl : D.k l - a*D.h l = 0) : D.r*c l = d l*a := by
    apply mul_right_cancel₀ (D.hn l)
    rw [mul_assoc,mul_assoc,← sub_eq_zero.mp hl,D.spec]
  by_contra ij
  apply D.geo.sep i j ij
  rw [bracket_apply]
  apply mul_left_cancel₀ D.rn
  rw [mul_sub,← mul_assoc,← mul_assoc,test i hi,test j hj]
  ring

/-- The diagonal relation recovers the missing value in a pencil test. -/
theorem pencil (a : ℝ) : 3 ≤ finrank ℝ (LinearMap.range (B - a • A)) := by
  refine le_of_eq (full_rank_of_detect _ ?_).symm
  intro s kill
  apply D.full
  have supported (i : Fin 4) (hne : D.k i - a*D.h i ≠ 0) :
      A (basisFrame i) s = 0 := by
    have hz := kill i
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,D.ea,D.eb,smul_eq_mul] at hz
    have zero : (D.k i - a*D.h i)*D.t i s = 0 := by rw [sub_mul,mul_assoc]; exact hz
    simp [D.ea,(mul_eq_zero.mp zero).resolve_left hne]
  intro i
  by_cases hi : D.k i - a*D.h i = 0
  · have hz := LinearMap.congr_fun D.geo.ac s
    rw [expand A c,LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hz
    · simp only [LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at hz
      exact (mul_eq_zero.mp hz).resolve_left (D.geo.cn i)
    · intro j _ ne
      simp [supported j (fun hj => ne (D.single_zero a j i hj hi))]
  · exact supported i hi


theorem zero_iff (i : Fin 4) (s : Motion) :
    M s (basisFrame i) = 0 ↔ D.t i s = 0 := by
  constructor
  · intro hz
    rw [D.fac] at hz
    have h := (pair_unique D.ind _ _ hz).1
    rw [D.ea,LinearMap.smul_apply,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (D.hn i)
  · intro h
    simp [D.fac s,D.ea,D.eb,h]

theorem moves (i : Fin 4) : Active M i := by
  by_contra hn
  apply D.tn i
  apply LinearMap.ext
  intro s
  exact (D.zero_iff i s).mp (Classical.byContradiction fun h => hn ⟨s,h⟩)

/-- A common annihilator at one anchor would force all other anchor
functionals to span the very same line, contradicting joint detection. -/
theorem projects (i : Fin 4) : P (basisFrame i) ≠ 0 ∨ Q (basisFrame i) ≠ 0 := by
  by_contra! hz
  obtain ⟨s,sn,hs,_⟩ := joint_null (D.t i) 0
  apply sn
  apply D.separates
  intro j
  have kill (u : Motion) (hu : D.t j u = 0) : D.t i u = 0 := by
    apply (D.zero_iff i u).mp
    apply D.geo.diff j i (D.moves j) _ u ((D.zero_iff j u).mpr hu)
    intro z
    simp [D.fac z,hz]
  obtain ⟨a,ha⟩ := proportional (D.tn j) kill
  have ne : a ≠ 0 := fun eq => D.tn i (ha.trans (by simp [eq]))
  rw [ha,LinearMap.smul_apply,smul_eq_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left ne

theorem position : ¬ (P c = 0 ∧ Q c = 0) := by
  intro hz
  obtain ⟨s,sn,hs,_⟩ := joint_null (D.t 0) 0
  have eq := D.geo.testDiff 0 (D.moves 0) (fun u => by simp [D.fac u,hz])
    s ((D.zero_iff 0 s).mpr hs)
  exact sn (D.full s (fun i => LinearMap.congr_fun eq (basisFrame i)))

theorem injective (x : Vec) (hp : P x = 0) (hq : Q x = 0) (hx : A x = 0) :
    x = 0 := by
  have rank := full_rank_of_detect A D.full
  have nc : c ≠ 0 := fun h => D.geo.cn 0 (congrFun h 0)
  obtain ⟨a,rfl⟩ := kernel_line A rank c nc D.geo.ac x hx
  by_cases ha : a = 0
  · simp [ha]
  rw [map_smul,smul_eq_mul] at hp hq
  exact False.elim (D.position
    ⟨(mul_eq_zero.mp hp).resolve_left ha,(mul_eq_zero.mp hq).resolve_left ha⟩)

theorem anchor_equation (i : Fin 4) :
    P (basisFrame i)*D.h i + Q (basisFrame i)*D.k i = 0 := by
  obtain ⟨s,hs⟩ := D.moves i
  have ne := mt (D.zero_iff i s).mpr hs
  have hz := D.geo.diag i s
  simp only [D.fac s,D.ea,D.eb,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul] at hz
  apply mul_right_cancel₀ ne
  linear_combination hz

theorem projected_equation (i : Fin 4) :
    P (basisFrame i)*d i = -D.r * c i * Q (basisFrame i) := by
  apply mul_right_cancel₀ (D.hn i)
  linear_combination d i * D.anchor_equation i + Q (basisFrame i) * D.spec i

theorem qne (i : Fin 4) : Q (basisFrame i) ≠ 0 := by
  intro q
  have eq := D.projected_equation i
  rw [q,mul_zero] at eq
  exact ((D.projects i).resolve_right (fun h => h q)) ((mul_eq_zero.mp eq).resolve_right (D.geo.dn i))

end Coefficients

def coordinates (P : Covector) : Vec := fun i => P (basisFrame i)

def plane (P Q : Covector) : Submodule ℝ Vec := LinearMap.ker (P.prod Q)

theorem plane_membership (P Q : Covector) (x : Vec) :
    x ∈ plane P Q ↔ P x = 0 ∧ Q x = 0 := by
  rw [plane,LinearMap.ker_prod]
  exact Iff.rfl

theorem plane_codim (P Q : Covector) :
    finrank ℝ Vec ≤ finrank ℝ (plane P Q) + 2 := by
  have h := (P.prod Q).finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (LinearMap.range (P.prod Q))
  have dim : finrank ℝ (ℝ × ℝ) = 2 := by simp
  unfold plane
  omega

/-- At any one pinned realization, all four projected ratios have
the same scale relative to the two test positions. -/
def Projection (c d p b : Vec) : Prop :=
  ∃ (r : ℝ) (w : Vec), r ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
    (∀ i, p i = r*c i*w i) ∧ (∀ i, b i = d i*w i)

theorem Coefficients.projection (D : Coefficients M A B c d P Q) :
    Projection c d (coordinates P) (coordinates Q) := by
  refine ⟨-D.r,fun i => Q (basisFrame i)/d i, neg_ne_zero.mpr D.rn,
    fun i => div_ne_zero (D.qne i) (D.geo.dn i),?_,?_⟩
  · intro i
    dsimp [coordinates]
    rw [← mul_div_assoc,eq_div_iff (D.geo.dn i),D.projected_equation]
  · intro i
    exact (mul_div_cancel₀ _ (D.geo.dn i)).symm

theorem projection_consequences {p b : Vec} (sep : Separated c d)
    (hp : Projection c d p b) :
    Separated p b ∧ ratio c d = ratio p b := by
  obtain ⟨r,w,rn,wn,ep,eb⟩ := hp
  have scale (i j : Fin 4) : bracket i j b p =
      (r*w i*w j)*bracket i j d c := by
    rw [bracket_apply,bracket_apply,ep,ep,eb,eb]
    ring
  constructor
  · intro i j ij
    rw [scale]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero rn (wn i)) (wn j)) (sep i j ij)
  · have h₁ := sep 0 3 (by decide)
    have h₂ := sep 1 2 (by decide)
    have w₀ := wn 0
    have w₁ := wn 1
    have w₂ := wn 2
    have w₃ := wn 3
    unfold ratio
    simp only [scale]
    field_simp
    ring

/-- Differentiable transport on the pinned fiber. The last condition is
the pointwise algebraic projection law, before taking cross-ratios. -/
def Path (c d p b : Vec) (D : Data) : Prop :=
  ∃ (F : ℝ → Frame) (x y w r : ℝ → Vec) (u v : Vec),
    (∀ i, Jet (fun t => F t i) (basisFrame i) (D.2.2 i)) ∧
    Jet x c u ∧ Jet y d v ∧ Jet w p 0 ∧ Jet r b 0 ∧
    Jet (fun t => Cross.position (F t) (x t)) c D.1 ∧
    Jet (fun t => Cross.position (F t) (y t)) d D.2.1 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), Separated (x t) (y t) ∧
      Projection (x t) (y t) (project (F t) (w t)) (project (F t) (r t))

theorem Path.realized {p b : Vec} {D : Data}
    (h : Path c d p b D) : Realized c d p b D := by
  obtain ⟨F,x,y,w,r,u,v,jF,jx,jy,jw,jr,px,py,near⟩ := h
  exact ⟨F,x,y,w,r,u,v,jF,jx,jy,jw,jr,px,py,
    near.mono fun _ ht => (projection_consequences ht.1 ht.2).2⟩

/-- Geometric transport data still to be supplied by the pinned fiber. -/
def Paths (M : FieldMap) (A B : Test) (c d : Vec) (P Q : Covector) : Prop :=
  ∃ x y z : Vec, ∀ q ∈ plane P Q, ∀ s, ∀ᶠ t : ℝ in 𝓝 0,
    Path c d (coordinates P) (coordinates Q)
      (metric (A.flip s) (B.flip s) (fun i => M s (basisFrame i)) (x + t • q) y z)

theorem Coefficients.impossible (D : Coefficients M A B c d P Q)
    (paths : Paths M A B c d P Q) : False := by
  obtain ⟨x,y,z,hr⟩ := paths
  have sep := (projection_consequences D.geo.sep D.projection).1
  apply impossible_transport D.geo.sep sep (plane P Q) (plane_codim P Q)
    (mt (plane_membership P Q c).mp D.position)
    A B (fun i s => M s (basisFrame i)) _ D.pencil _ x y z
  · intro q hq s
    exact (hr q hq s).mono fun _ h => h.realized
  · intro u hu he
    obtain ⟨up,uq⟩ := (plane_membership P Q u).mp hu
    exact D.injective u up uq he
  · intro q hq s i
    obtain ⟨hp,hb⟩ := (plane_membership P Q q).mp hq
    simp [D.fac s,hp,hb]


section PolynomialBridge

/-- Extend a polynomial identity from a nonempty open set along affine
lines. No claim about generic points is needed once the open set is given. -/
theorem extend_open {G : Vec → Prop} (openG : IsOpen {z | G z}) (ne : ∃ z, G z)
    (p : MvPolynomial (Fin 4) ℝ) (zero : ∀ z, G z → eval z p = 0) : p = 0 := by
  obtain ⟨u,hu⟩ := ne
  apply MvPolynomial.funext
  intro z
  let path : ℝ → Vec := fun a => u + a • (z-u)
  let F := MvPolynomial.eval₂Hom (σ := Fin 4) Polynomial.C
    (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C ((z-u) i))
  have along (a : ℝ) (q : MvPolynomial (Fin 4) ℝ) :
      Polynomial.eval a (F q) = eval (path a) q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [F]
    | add x y hx hy => simp [hx,hy]
    | mul_X x i hx =>
      rw [map_mul,Polynomial.eval_mul,hx,map_mul]
      simp [F,path]
  have near : ∀ᶠ a in 𝓝 (0 : ℝ), G (path a) := by
    have hc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
    exact (openG.preimage hc).mem_nhds (by simpa [path] using hu)
  have eq : F p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℝ)
    exact near.mono fun a ha => by simp [along,zero _ ha]
  have done := along 1 p
  simpa [eq,path,add_comm] using done.symm

/-- Canonical polynomial coefficients of a test, using the three motion
coordinates and the four anchor columns. -/
def polynomials (T : Test) : Row := fun j =>
  ∑ i, C (T (basisFrame i) (Pi.single j 1)) * X i

theorem homogeneous (T : Test) (j : Fin 3) : (polynomials T j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)

theorem evaluate_polynomials (T : Test) (z : Vec) (s : Motion) :
    T z s = Signed.evaluate (polynomials T) z ⬝ᵥ s := by
  have e (j : Fin 3) :
      Signed.evaluate (polynomials T) z j = T z (Pi.single j 1) := by
    rw [expand T z]
    simp [Signed.evaluate,polynomials,LinearMap.sum_apply,mul_comm]
  have decomp : ∑ j, s j • (Pi.single j (1 : ℝ) : Motion) = s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← decomp]
  simp only [map_sum,map_smul,smul_eq_mul,dotProduct,e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The i-th velocity coordinate of M(·)z, as a linear test in z. -/
def column (M : FieldMap) (i : Fin 4) : Test :=
  { toFun := fun z => (LinearMap.applyₗ (basisFrame i)).comp (M.flip z)
    map_add' := by intro x y; apply LinearMap.ext; intro s; simp
    map_smul' := by intro a x; apply LinearMap.ext; intro s; simp }


/-- Restricting or repeating the columns of a singular three by three
matrix still gives zero determinant. -/
theorem restricted_det (x y z s : Three) (sn : s ≠ 0)
    (hx : x ⬝ᵥ s = 0) (hy : y ⬝ᵥ s = 0) (hz : z ⬝ᵥ s = 0) (i j k : Fin 3) :
    det ![![x i,x j,x k], ![y i,y j,y k], ![z i,z j,z k]] = 0 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![x,y,z]
  have ker : R *ᵥ s = 0 := by
    funext a
    fin_cases a
    · exact hx
    · exact hy
    · exact hz
  have singular : R.det = 0 := Classical.byContradiction fun h =>
    sn (Matrix.eq_zero_of_mulVec_eq_zero h ker)
  let F : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun a b => if a = ![i,j,k] b then 1 else 0
  have eq : !![x i,x j,x k; y i,y j,y k; z i,z j,z k] = R * F := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [F,Matrix.of_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    fin_cases a <;> fin_cases b <;> rfl
  change det !![x i,x j,x k; y i,y j,y k; z i,z j,z k] = _
  rw [eq,Matrix.det_mul,singular,zero_mul]

/-- A restored nonzero motion lies in the joint kernel at every parameter.
Consequently the polynomial determinant identities hold for every row
of the interpolation operator. -/
theorem determinants {G : Vec → Prop} (openG : IsOpen {z | G z}) (ne : ∃ z, G z)
    (g : Vec → Motion) (sn : ∀ z, G z → g z ≠ 0)
    (ha : ∀ z, G z → A z (g z) = 0) (hb : ∀ z, G z → B z (g z) = 0)
    (hm : ∀ z, G z → M (g z) z = 0)
    (l : Fin 4) (i j k : Fin 3) :
    det ![![polynomials A i,polynomials A j,polynomials A k],
          ![polynomials B i,polynomials B j,polynomials B k],
          ![polynomials (column M l) i,polynomials (column M l) j,polynomials (column M l) k]] = 0 := by
  apply extend_open openG ne
  intro z hz
  have he : column M l z (g z) = 0 := LinearMap.congr_fun (hm z hz) (basisFrame l)
  have a := ha z hz
  have b := hb z hz
  rw [evaluate_polynomials] at a b he
  have eq := restricted_det _ _ _ _ (sn z hz) a b he i j k
  simp only [Matrix.det_fin_three,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,map_sub,map_add,map_mul,Signed.evaluate] at eq ⊢
  exact eq

theorem pivot (z : Vec)
    (ind : LinearIndependent ℝ
      ![Signed.evaluate (polynomials A) z,Signed.evaluate (polynomials B) z]) :
    ∃ i j, Minors.minor (polynomials A) (polynomials B) i j ≠ 0 := by
  by_contra! hz
  have kill (i j : Fin 3) :
      Signed.evaluate (polynomials A) z i * Signed.evaluate (polynomials B) z j -
      Signed.evaluate (polynomials A) z j * Signed.evaluate (polynomials B) z i = 0 := by
    simpa [Signed.evaluate,Minors.minor] using congrArg (eval z) (hz i j)
  apply (crossProduct_ne_zero_iff_linearIndependent.mpr ind)
  funext i
  fin_cases i
  · exact kill 1 2
  · exact kill 2 0
  · exact kill 0 1

end PolynomialBridge

def IndependentAt (A B : Test) (z : Vec) :=
  LinearIndependent ℝ ![Signed.evaluate (polynomials A) z,Signed.evaluate (polynomials B) z]

def Primitive (A B : Test) :=
  ∀ r, (∀ i j, r ∣ Minors.minor (polynomials A) (polynomials B) i j) → IsUnit r

/-- All restoration information is local to one nonempty open set. -/
structure Restored (M : FieldMap) (A B : Test) (G : Vec → Prop) (g : Vec → Motion) : Prop where
  openG : IsOpen {z | G z}
  ne : ∃ z, G z
  ind : ∀ z, G z → IndependentAt A B z
  ha : ∀ z, G z → A z (g z) = 0
  hb : ∀ z, G z → B z (g z) = 0
  kill : ∀ z, G z → M (g z) z = 0
  sym : ∀ z, G z → 3 ≤ finrank ℝ (LinearMap.range (M (g z) + (M (g z)).flip))

variable {G : Vec → Prop} {g : Vec → Motion}

theorem Restored.factor (R : Restored M A B G g) (prim : Primitive A B) :
    ∃ P Q, Factor M A B P Q ∧ LinearIndependent ℝ ![P,Q] ∧ Detect M := by
  obtain ⟨z,hz⟩ := R.ne
  have nz (x : Vec) (hx : G x) : g x ≠ 0 := by
    intro h
    obtain ⟨w,hw⟩ := not_line_of_sym_rank _ (R.sym x hx) 0
    exact hw 0 (by simp [h])
  have link (i : Fin 4) (x : Vec) (s : Motion) :
      M s x (basisFrame i) = Signed.evaluate (polynomials (column M i)) x ⬝ᵥ s :=
    evaluate_polynomials (column M i) x s
  obtain ⟨P,Q,f⟩ := factor_of_minors M A B (polynomials A) (polynomials B)
    (fun i => polynomials (column M i)) (homogeneous A) (homogeneous B)
    (fun i => homogeneous (column M i)) (pivot z (R.ind z hz)) prim
    (determinants R.openG R.ne g nz R.ha R.hb R.kill)
    (evaluate_polynomials A) (evaluate_polynomials B) link
  refine ⟨P,Q,f,factor_independent f (R.sym z hz),?_⟩
  apply detect_of_kernel f _ _ z (evaluate_polynomials A z) (evaluate_polynomials B z)
    (R.ind z hz) (g z) _ _ (R.sym z hz)
  · rw [← evaluate_polynomials]; exact R.ha z hz
  · rw [← evaluate_polynomials]; exact R.hb z hz

theorem Restored.nonzero (R : Restored M A B G g) (z : Vec) (hz : G z) :
    A z ≠ 0 ∧ B z ≠ 0 := by
  have ind := linearIndependent_fin2.mp (R.ind z hz)
  have nz (T : Test) (h : T z = 0) : Signed.evaluate (polynomials T) z = 0 := by
    funext j
    have h' := evaluate_polynomials T z (Pi.single j 1)
    simpa [h] using h'.symm
  constructor
  · intro h
    apply ind.2 0
    exact (zero_smul _ _).trans (nz A h).symm
  · exact fun h => ind.1 (nz B h)

theorem Restored.ranks (R : Restored M A B G g) :
    2 ≤ finrank ℝ (LinearMap.range A) ∧ 2 ≤ finrank ℝ (LinearMap.range B) := by
  obtain ⟨_,_,tests⟩ := rank_reduction (open_parameters G R.ne R.openG)
    M R.kill R.sym 2 (by simp [Motion,Three]) le_rfl
  exact ⟨tests A (fun z hz => (R.nonzero z hz).1) R.ha,
    tests B (fun z hz => (R.nonzero z hz).2) R.hb⟩

/-- A test with rank at least two cannot be one of the anchor
velocities, which each depend on a single functional. -/
theorem excludes_anchor (T : Test) (rank : 2 ≤ finrank ℝ (LinearMap.range T))
    (i : Fin 4) (t : Rate) (kill : ∀ s, t s = 0 → M s (basisFrame i) = 0) :
    ¬ (∀ s, M s (basisFrame i) = T.flip s) := by
  intro h
  have sub : LinearMap.ker t ≤ LinearMap.ker T.flip := by
    intro s hs
    rw [LinearMap.mem_ker,← h]
    exact kill s hs
  have bound := Submodule.finrank_mono sub
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker T.flip)
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at e
  have hT := t.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (LinearMap.range t)
  have dim : finrank ℝ ℝ = 1 := by simp
  change finrank ℝ (LinearMap.ker T.flip) + finrank ℝ (LinearMap.range T) = _ at e
  omega


section Differential

/-- Form of differentiated orthogonality for all nearby changes of
one inverse column of the physical three-dimensional metric. -/
def MetricVariation (a b : Motion → Covector) (p : Vec) :=
  (∀ s, a s p = 0) → ∃ u v : Motion → Three,
    (∀ s, u s = 0 ↔ a s = 0) ∧ (∀ s, v s = 0 ↔ b s = 0) ∧
    ∀ s, u s = 0 → ∀ t q : Three, ∃ (x : Three) (w : ℝ),
       ∀ᶠ r : ℝ in 𝓝 0,
         ((x+r • q) ⬝ᵥ v s) * ((x+r • q) ⬝ᵥ u t) + w = 0

/-- Taking the second difference before changing the metric to
rank one avoids any singular transformations. -/
theorem metric_rank_one (x q u v : Three) (w : ℝ)
    (near : ∀ᶠ r : ℝ in 𝓝 0, ((x+r • q) ⬝ᵥ v) * ((x+r • q) ⬝ᵥ u) + w = 0) :
    (q ⬝ᵥ v) * (q ⬝ᵥ u) = 0 := by
  have hn : ∀ᶠ r : ℝ in 𝓝 0, ((x+(-r) • q) ⬝ᵥ v) * ((x+(-r) • q) ⬝ᵥ u) + w = 0 :=
    (show Filter.Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.tendsto (0 : ℝ))).eventually near
  obtain ⟨t,ht,h₁,h₂⟩ := (near.and hn).exists_gt
  have h₀ : (x ⬝ᵥ v) * (x ⬝ᵥ u) + w = 0 := by simpa using near.self_of_nhds
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at h₁ h₂
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht.ne'))
  linear_combination h₁ + h₂ - 2 * h₀

theorem MetricVariation.inclusion {a b : Motion → Covector} {p : Vec}
    (H : MetricVariation a b p) (act : ∃ s, a s ≠ 0) (hz : ∀ s, a s p = 0) :
    ∀ s, a s = 0 → b s = 0 := by
  obtain ⟨u,v,hu,hv,ortho⟩ := H hz
  obtain ⟨t,ht⟩ := act
  intro s hs
  apply (hv s).mp
  apply metric_kernel u v ⟨t,mt (hu t).mp ht⟩ _ s ((hu s).mpr hs)
  intro m hm k q
  obtain ⟨x,w,h⟩ := ortho m hm k q
  exact metric_rank_one x q (u k) (v m) w h

/-- Inputs available before showing that the test labels are distinct
from the anchors. Genericity of coefficients is requested only after
the test velocity maps have been separated from all anchor maps. -/
structure FrameData (M : FieldMap) (A B : Test) (c d : Vec) : Prop where
  diag : ∀ i s, M s (basisFrame i) (basisFrame i) = 0
  ac : A c = 0
  bd : B d = 0
  anchors : ∀ i j, MetricVariation (fun s => M s (basisFrame i))
    (fun s => M s (basisFrame j)) (basisFrame j)
  outer : ∀ i, MetricVariation (fun s => M s (basisFrame i)) A.flip c
  generic : (∀ i, ¬ (∀ s, M s (basisFrame i) = A.flip s)) →
    (∀ i, ¬ (∀ s, M s (basisFrame i) = B.flip s)) →
    (∀ i, c i ≠ 0) ∧ (∀ i, d i ≠ 0) ∧ Separated c d

theorem FrameData.geometry (H : FrameData M A B c d) (R : Restored M A B G g)
    (f : Factor M A B P Q) (ind : LinearIndependent ℝ ![P,Q]) (detect : Detect M) :
    Geometry M A B c d := by
  have diff : AnchorInclusion M := fun i j => (H.anchors i j).inclusion
  obtain ⟨t,h,k,hk⟩ := rank_one_anchors f ind detect diff H.diag
  have kill (i : Fin 4) (s : Motion) (hs : t i s = 0) : M s (basisFrame i) = 0 := by
    simp [f s,(hk i).1,(hk i).2.1,hs]
  obtain ⟨cn,dn,sep⟩ := H.generic
    (fun i => excludes_anchor A R.ranks.1 i (t i) (kill i))
    (fun i => excludes_anchor B R.ranks.2 i (t i) (kill i))
  exact ⟨H.diag,diff,fun i => (H.outer i).inclusion,H.ac,H.bd,cn,dn,sep⟩

/-- Conditional exclusion of the coprime case. The inputs are the
restoration on an open set, the frame data with nearby differentiated
metric equations, and the transport of the pinned motions. -/
theorem impossible_coprime (R : Restored M A B G g) (prim : Primitive A B)
    (H : FrameData M A B c d)
    (transport : ∀ P Q, Coefficients M A B c d P Q → Paths M A B c d P Q) : False := by
  obtain ⟨P,Q,f,ind,detect⟩ := R.factor prim
  obtain ⟨z,hz⟩ := R.ne
  have a : A ≠ 0 := fun eq => (R.nonzero z hz).1 (by rw [eq]; rfl)
  have b : B ≠ 0 := fun eq => (R.nonzero z hz).2 (by rw [eq]; rfl)
  obtain ⟨D⟩ := coefficients (H.geometry R f ind detect) f ind detect a b
  exact D.impossible (transport P Q D)

end Differential


section PlaneDerivative

namespace Coefficients
variable (D : Coefficients M A B c d P Q)
include D

def triple (omitted : Fin 4) : Motion →ₗ[ℝ] Motion :=
  LinearMap.pi fun i : Fin 3 => D.t (omitted.succAbove i)

/-- Any three anchor functionals are coordinates on the motion space. -/
theorem triple_bijective (o : Fin 4) : Function.Bijective (D.triple o) := by
  suffices inj : Function.Injective (D.triple o) from
    ⟨inj,LinearMap.surjective_of_injective inj⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro s hs
  have other (j : Fin 4) (hj : j ≠ o) : A (basisFrame j) s = 0 := by
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
    have hz : D.t (o.succAbove i) s = 0 := congrFun hs i
    simp [D.ea,hz]
  apply D.full
  intro i
  by_cases io : i = o
  · subst i
    have hz := LinearMap.congr_fun D.geo.ac s
    rw [expand A c,LinearMap.sum_apply,Finset.sum_eq_single_of_mem o (Finset.mem_univ o)] at hz
    · simp only [LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at hz
      exact (mul_eq_zero.mp hz).resolve_left (D.geo.cn o)
    · intro j _ ne
      simp [other j ne]
  · exact other i io

theorem distinct_lines (i j : Fin 4) (ne : i ≠ j) :
    D.h i * D.k j - D.h j * D.k i ≠ 0 := by
  intro hz
  apply ne
  apply D.single_zero (D.k i / D.h i)
  · rw [div_mul_cancel₀ _ (D.hn i),sub_self]
  · rw [sub_eq_zero,div_mul_eq_mul_div,eq_div_iff (D.hn i)]
    rw [mul_comm,sub_eq_zero.mp hz,mul_comm]

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Pairwise intersections of the anchor kernels span the tangent space.
The statement is expressed by testing with an arbitrary linear map. -/
theorem pair_kernels (L : Motion →ₗ[ℝ] W)
    (kills : ∀ i j, i ≠ j → ∀ s, D.t i s = 0 → D.t j s = 0 → L s = 0) :
    L = 0 := by
  let E := LinearEquiv.ofBijective (D.triple 0) (D.triple_bijective 0)
  have onbasis (a : Fin 3) : L (E.symm (Pi.single a 1)) = 0 := by
    obtain ⟨i,j,ine,jne,ne⟩ : ∃ i j : Fin 3, i ≠ a ∧ j ≠ a ∧ i ≠ j :=
      (by decide : ∀ a : Fin 3, ∃ i j : Fin 3, i ≠ a ∧ j ≠ a ∧ i ≠ j) a
    let o : Fin 4 := 0
    have val (k : Fin 3) (hk : k ≠ a) :
        D.t (o.succAbove k) (E.symm (Pi.single a 1)) = 0 := by
      change E (E.symm (Pi.single a 1)) k = 0
      rw [E.apply_symm_apply,Pi.single_apply,if_neg hk]
    exact kills _ _ (Fin.succAbove_right_injective.ne ne) _ (val i ine) (val j jne)
  apply LinearMap.ext
  intro s
  have decomp : ∑ j, E s j • (Pi.single j (1 : ℝ) : Motion) = E s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg (fun x => L (E.symm x)) decomp
  simpa [map_sum,onbasis] using h.symm

/-- Let L and N be the two derivatives of a moving frame modulo the
plane. A velocity line stationary along the kernel of its anchor forces
the corresponding combination of these derivatives to vanish there.
Consequently the plane itself is stationary. -/
theorem stationary_plane (L N : Motion →ₗ[ℝ] W)
    (line : ∀ i s, D.t i s = 0 → D.h i • L s + D.k i • N s = 0) :
    L = 0 ∧ N = 0 := by
  have both (i j : Fin 4) (ne : i ≠ j) (s : Motion)
      (hi : D.t i s = 0) (hj : D.t j s = 0) : L s = 0 ∧ N s = 0 := by
    have left : (D.h i * D.k j - D.h j * D.k i) • L s =
        D.k j • (D.h i • L s + D.k i • N s) -
        D.k i • (D.h j • L s + D.k j • N s) := by module
    have right : (D.h i * D.k j - D.h j * D.k i) • N s =
        D.h i • (D.h j • L s + D.k j • N s) -
        D.h j • (D.h i • L s + D.k i • N s) := by module
    rw [line i s hi,line j s hj,smul_zero,smul_zero,sub_zero] at left right
    exact ⟨(smul_eq_zero.mp left).resolve_left (D.distinct_lines i j ne),
      (smul_eq_zero.mp right).resolve_left (D.distinct_lines i j ne)⟩
  exact ⟨D.pair_kernels L (fun i j ne s hi hj => (both i j ne s hi hj).1),
    D.pair_kernels N (fun i j ne s hi hj => (both i j ne s hi hj).2)⟩

end Coefficients
end PlaneDerivative


section MovingBasis

/-- The cross ratio is unchanged under any invertible change of
the two covectors spanning the plane, even if the evaluation columns
are not in the original basis. -/
theorem ratio_change (F : Frame) (p b : Vec) (a u v w : ℝ)
    (hn : a*w-u*v ≠ 0) :
    ratio (project F (a • p + u • b)) (project F (v • p + w • b)) =
      ratio (project F p) (project F b) := by
  have change (g h : ℝ) (i : Fin 4) : project F (g • p + h • b) i =
      g * project F p i + h * project F b i := by
    simp only [project,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  have br (i j : Fin 4) :
      bracket i j (project F (v • p + w • b)) (project F (a • p + u • b)) =
        (a*w-u*v)*bracket i j (project F b) (project F p) := by
    simp only [bracket_apply,change]
    ring
  unfold ratio
  simp only [br,mul_mul_mul_comm (a*w-u*v) _ (a*w-u*v)]
  exact mul_div_mul_left _ _ (mul_ne_zero hn hn)

/-- Subtract a first-order frame change from one path. -/
def corrected (w r : ℝ → Vec) (a b : ℝ) (t : ℝ) :=
  (1-t*a) • w t + (-(t*b)) • r t

theorem corrected_jet {w r : ℝ → Vec} {p q l n : Vec}
    (hw : Jet w p l) (hr : Jet r q n) (a b : ℝ) (eq : a • p + b • q = l) :
    Jet (corrected w r a b) p 0 := by
  refine ⟨by simp [corrected,hw.1],fun i => ?_⟩
  have g := ((((hasDerivAt_id' (0 : ℝ)).mul_const a).const_sub 1).mul (hw.2 i)).add
    ((((hasDerivAt_id' (0 : ℝ)).mul_const b).neg).mul (hr.2 i))
  have val : l i = a*p i + b*q i := congrFun eq.symm i
  simpa [corrected,hw.1,hr.1,val,sub_eq_add_neg,add_assoc] using g

/-- The paths are allowed to use a varying basis. At each nearby point
the same algebraic coefficients are supplied in its own anchor frame. -/
def MovingPath (c d p b l n : Vec) (D : Data) : Prop :=
  ∃ (F : ℝ → Frame) (x y w r : ℝ → Vec) (u v : Vec),
    (∀ i, Jet (fun t => F t i) (basisFrame i) (D.2.2 i)) ∧
    Jet x c u ∧ Jet y d v ∧ Jet w p l ∧ Jet r b n ∧
    Jet (fun t => Cross.position (F t) (x t)) c D.1 ∧
    Jet (fun t => Cross.position (F t) (y t)) d D.2.1 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ M' A' B' P' Q',
      Nonempty (Coefficients M' A' B' (x t) (y t) P' Q') ∧
      coordinates P' = project (F t) (w t) ∧ coordinates Q' = project (F t) (r t)

theorem MovingPath.realized {p b l n : Vec} {D : Data}
    (h : MovingPath c d p b l n D) (hl : l ∈ span ℝ {p,b}) (hn : n ∈ span ℝ {p,b}) :
    Realized c d p b D := by
  obtain ⟨a,u,h₁⟩ := mem_span_pair.mp hl
  obtain ⟨v,j,h₂⟩ := mem_span_pair.mp hn
  obtain ⟨F,x,y,w,r,hx,hy,jF,jx,jy,jw,jr,px,py,near⟩ := h
  refine ⟨F,x,y,corrected w r a u,corrected r w j v,hx,hy,jF,jx,jy,
    corrected_jet jw jr a u h₁,corrected_jet jr jw j v ((add_comm _ _).trans h₂),px,py,?_⟩
  have cont : ContinuousAt
      (fun t : ℝ => (1-t*a)*(1-t*j) - (-(t*u))*(-(t*v))) 0 := by fun_prop
  have around := cont.eventually_ne (y := 0) (by simp)
  apply (near.and around).mono
  rintro t ⟨⟨_,_,_,_,_,⟨D'⟩,eq,eq'⟩,ne⟩
  have rate := (projection_consequences D'.geo.sep D'.projection).2
  rw [eq,eq'] at rate
  unfold corrected
  rw [add_comm ((1-t*j) • r t),ratio_change _ _ _ _ _ _ _ ne]
  exact rate

end MovingBasis

/-- Remaining input from smooth geometry. At each transformed pinned
fiber the two covectors vary differentiably, with derivatives L and N.
The first condition records the first-order constancy of the line of
anchor i along motions fixing i, modulo the plane. The second specifies
the positional transport and the existence of the local moving frame. -/
def Transported (D : Coefficients M A B c d P Q) : Prop :=
  ∃ x y z : Vec, ∀ q ∈ plane P Q, ∀ᶠ t : ℝ in 𝓝 0,
    ∃ L N : Motion →ₗ[ℝ] Vec,
      (∀ i s, D.t i s = 0 →
        D.h i • L s + D.k i • N s ∈ span ℝ {coordinates P,coordinates Q}) ∧
      (∀ s, MovingPath c d (coordinates P) (coordinates Q) (L s) (N s)
        (metric (A.flip s) (B.flip s) (fun i => M s (basisFrame i)) (x + t • q) y z))

theorem Coefficients.impossible_transport (D : Coefficients M A B c d P Q)
    (paths : Transported D) : False := by
  obtain ⟨x,y,z,hr⟩ := paths
  have sep := (projection_consequences D.geo.sep D.projection).1
  apply Cross.impossible_transport D.geo.sep sep (plane P Q) (plane_codim P Q)
    (mt (plane_membership P Q c).mp D.position)
    A B (fun i s => M s (basisFrame i)) _ D.pencil _ x y z
  · intro q hq s
    apply (hr q hq).mono
    rintro t ⟨L,N,lines,move⟩
    let W := span ℝ {coordinates P,coordinates Q}
    have zero (u : Vec) : W.mkQ u = 0 ↔ u ∈ W := Submodule.Quotient.mk_eq_zero W
    have diff := D.stationary_plane (W.mkQ.comp L) (W.mkQ.comp N) (by
      intro i u hu
      simpa only [LinearMap.comp_apply,map_add,map_smul] using
        (zero _).mpr (lines i u hu))
    exact (move s).realized ((zero _).mp (LinearMap.congr_fun diff.1 s))
      ((zero _).mp (LinearMap.congr_fun diff.2 s))
  · intro u hu he
    obtain ⟨up,uq⟩ := (plane_membership P Q u).mp hu
    exact D.injective u up uq he
  · intro q hq s i
    obtain ⟨hp,hb⟩ := (plane_membership P Q q).mp hq
    simp [D.fac s,hp,hb]

/-- With the moving-frame hypothesis the coprime case is impossible.
This supplies the precise nonunit common divisor required by the
common-factor branch, for the polynomial rows of A and B. -/
theorem Restored.common_divisor (R : Restored M A B G g)
    (H : FrameData M A B c d)
    (transport : ∀ P Q (D : Coefficients M A B c d P Q), Transported D) :
    ∃ p, ¬ IsUnit p ∧ ∀ i j, p ∣ Minors.minor (polynomials A) (polynomials B) i j := by
  apply Classical.byContradiction
  intro no
  have prim : Primitive A B := by
    intro p hp
    exact Classical.byContradiction fun hn => no ⟨p,hn,hp⟩
  obtain ⟨P,Q,f,ind,detect⟩ := R.factor prim
  obtain ⟨z,hz⟩ := R.ne
  have a : A ≠ 0 := fun eq => (R.nonzero z hz).1 (by rw [eq]; rfl)
  have b : B ≠ 0 := fun eq => (R.nonzero z hz).2 (by rw [eq]; rfl)
  obtain ⟨D⟩ := coefficients (H.geometry R f ind detect) f ind detect a b
  exact D.impossible_transport (transport P Q D)

end Graver.Deletion.Coprime


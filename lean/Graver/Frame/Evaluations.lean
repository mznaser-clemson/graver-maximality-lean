import Graver.Spatial.Classification
import Graver.Spatial.Midpoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The eight vanishing conditions in the adjacent-low argument. The
overlap case is handled by replacing a duplicated evaluation with a
pair sum, justified by singularity at the duplicated point. -/
noncomputable section
namespace Graver.Stack
open Spatial MvPolynomial
abbrev J := Fin 4
abbrev Pair := J × J
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

def bary (x : Fin 3 → R) : J → R := Fin.cons (1 - ∑ j, x j) x
def unit (R : Type) [CommRing R] (i : J) : J → R := Pi.single i 1
def outer (x : J → R) (p : Pair) : R := x p.1 * x p.2
def skew (R : Type) [CommRing R] (i j : J) : Pair → R :=
  Pi.single (i,j) 1 - Pi.single (j,i) 1
def sample (a b : J → Fin n) (p : Slot n → R) (i : J) : J → R :=
  if b i = a i then bary (fun j => p (a i,j)) + bary (fun j => p (a (i+1),j))
  else bary (fun j => p (b i,j))

/-- The diagonal records the four original points. The cycle records the
four samples. Two opposite pairs complete the ten quadratic tests. The
other six rows encode the symmetry of a bilinear form. -/
def tests (a b : J → Fin n) (p : Slot n → R) : Matrix Pair Pair R :=
  Matrix.of fun ij =>
    let i := ij.1
    let j := ij.2
    if j = i then outer (bary (fun k => p (a i,k)))
    else if j = i + 1 then outer (sample a b p i)
    else if j = i + 2 ∧ i < 2 then outer (unit R i + unit R j)
    else skew R i j

private theorem testsRow (a b : J → Fin n) (p : Slot n → R) (i j : J) :
    tests a b p (i,j) =
    if j = i then outer (bary (fun k => p (a i,k)))
    else if j = i + 1 then outer (sample a b p i)
    else if j = i + 2 ∧ i < 2 then outer (unit R i + unit R j)
    else skew R i j := rfl

private theorem mapBary (f : R →+* S) (x : Fin 3 → R) (i : J) :
    f (bary x i) = bary (f ∘ x) i := by
  cases i using Fin.cases <;> simp [bary]

private theorem mapSample (f : R →+* S) (a b : J → Fin n) (p : Slot n → R) (i k : J) :
    f (sample a b p i k) = sample a b (f ∘ p) i k := by
  unfold sample
  split_ifs <;> simp [mapBary,Function.comp_def]

private theorem mapTests (f : R →+* S) (a b : J → Fin n) (p : Slot n → R) :
    f.mapMatrix (tests a b p) = tests a b (f ∘ p) := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,tests,Matrix.of_apply]
  split_ifs <;> simp [outer,skew,unit,Pi.single_apply,mapBary,mapSample,Function.comp_def]


private theorem recover (x : J → ℚ) (h : ∑ i, x i = 1) :
    bary (fun j => x j.succ) = x := by
  funext i
  cases i using Fin.cases
  · rw [Fin.sum_univ_succ] at h
    simp only [bary,Fin.cons_zero]
    linear_combination -h
  · simp [bary]

/-- Label each common vertex by the same index in the two lists. -/
structure Lists (a b : J → Fin n) : Prop where
  first : Function.Injective a
  second : Function.Injective b
  overlap : ∀ i j, a i = b j → i = j

private theorem configuration (a b : J → Fin n) (h : Lists a b) :
    ∃ p : Slot n → ℚ,
      (∀ i, bary (fun j => p (a i,j)) = unit ℚ i) ∧
      ∀ i, ∃ t : ℚ, t ≠ 0 ∧ sample a b p i = t • (unit ℚ i + unit ℚ (i+1)) := by
  classical
  let w (i : J) := ((2:ℚ)⁻¹) • (unit ℚ i + unit ℚ (i+1))
  let f := Function.extend b w (fun _ => 0)
  let g := Function.extend a (unit ℚ) f
  let p := fun s : Slot n => g s.1 s.2.succ
  have hu (i : J) : ∑ j, unit ℚ i j = 1 := by simp [unit,Pi.single_apply]
  have ha (i : J) : bary (fun j => p (a i,j)) = unit ℚ i := by
    simp only [p,g,h.first.extend_apply]
    exact recover _ (hu i)
  refine ⟨p,ha,fun i => ?_⟩
  unfold sample
  split_ifs with e
  · exact ⟨1,one_ne_zero,by rw [one_smul,ha,ha]⟩
  · have out : ¬ ∃ j, a j = b i := by
      rintro ⟨j,hj⟩
      have eq := h.overlap j i hj
      subst j
      exact e hj.symm
    have hb : g (b i) = w i := by
      rw [show g (b i) = f (b i) from Function.extend_apply' _ _ _ out]
      exact h.second.extend_apply _ _ _
    refine ⟨2⁻¹,by norm_num,?_⟩
    simp only [p,hb]
    apply recover
    unfold w
    simp only [Pi.smul_apply,Pi.add_apply,← Finset.smul_sum,Finset.sum_add_distrib,hu]
    norm_num


private theorem value1 (x : Pair → R) (i : J) : outer (unit R i) ⬝ᵥ x = x (i,i) := by
  simp [dotProduct,outer,unit,Pi.single_apply,Fintype.sum_prod_type,ite_mul,mul_ite]

private theorem value2 (x : Pair → R) (i j : J) (t : R) :
    outer (t • (unit R i + unit R j)) ⬝ᵥ x =
      t^2 * (x (i,i) + x (i,j) + x (j,i) + x (j,j)) := by
  have eq : outer (t • (unit R i + unit R j)) =
      (t^2) • (Pi.single (i,i) 1 + Pi.single (i,j) 1 + Pi.single (j,i) 1 + Pi.single (j,j) 1 :
        Pair → R) := by
    funext p
    have aux (a b : J) : (Pi.single (a,b) 1 : Pair → R) p =
        unit R a p.1 * unit R b p.2 := by
      simp only [unit,Pi.single_apply,Prod.ext_iff]
      by_cases ha : p.1 = a <;> by_cases hb : p.2 = b <;> simp [ha,hb]
    simp only [outer,aux,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [eq,smul_dotProduct,add_dotProduct,add_dotProduct,add_dotProduct]
  simp [single_dotProduct]

private theorem value3 (x : Pair → R) (i j : J) :
    skew R i j ⬝ᵥ x = x (i,j) - x (j,i) := by
  simp [skew,sub_dotProduct,single_dotProduct]

private theorem spec (a b : J → Fin n) (h : Lists a b) :
    ∃ p : Slot n → ℚ, (tests a b p).det ≠ 0 := by
  obtain ⟨p,ha,hb⟩ := configuration a b h
  refine ⟨p,?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y eq
  let w := x - y
  have zero : (tests a b p).mulVec w = 0 := by
    unfold w
    rw [Matrix.mulVec_sub,eq,sub_self]
  have row (i j : J) : tests a b p (i,j) ⬝ᵥ w = 0 := congrFun zero (i,j)
  have diag (i : J) : w (i,i) = 0 := by
    simpa [testsRow,ha,value1] using row i i
  have sym (i j : J) (h : j ≠ i) (h1 : j ≠ i+1) (h2 : ¬(j=i+2 ∧ i<2)) :
      w (i,j) = w (j,i) := by
    apply sub_eq_zero.mp
    simpa only [testsRow,if_neg h,if_neg h1,if_neg h2,value3] using row i j
  have kill (i j : J) (e : j=i+1 ∨ (j=i+2 ∧ i<2)) :
      w (i,j) = 0 ∧ w (j,i) = 0 := by
    have rev : i ≠ j ∧ i ≠ j+1 ∧ ¬(i=j+2 ∧ j<2) := by
      revert e
      exact (by decide : ∀ i j : J, j=i+1 ∨ (j=i+2 ∧ i<2) →
        i ≠ j ∧ i ≠ j+1 ∧ ¬(i=j+2 ∧ j<2)) i j
    have s := sym j i rev.1 rev.2.1 rev.2.2
    have test : ∃ t : ℚ, t ≠ 0 ∧ tests a b p (i,j) = outer (t • (unit ℚ i + unit ℚ j)) := by
      simp only [testsRow,if_neg (Ne.symm rev.1)]
      by_cases h1 : j=i+1
      · obtain ⟨t,nt,et⟩ := hb i
        exact ⟨t,nt,by rw [if_pos h1,et,h1]⟩
      · exact ⟨1,one_ne_zero,by rw [if_neg h1,if_pos (e.resolve_left h1),one_smul]⟩
    obtain ⟨t,nt,et⟩ := test
    have hz := row i j
    rw [et,value2,diag,diag,zero_add,add_zero,s] at hz
    have e' := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ nt)
    have first : w (i,j) = 0 := by linear_combination e' / 2
    exact ⟨first,s.trans first⟩
  apply sub_eq_zero.mp
  funext ij
  obtain ⟨i,j⟩ := ij
  rcases (by decide : ∀ i j : J, i=j ∨ (j=i+1 ∨ (j=i+2 ∧ i<2)) ∨
    (i=j+1 ∨ (i=j+2 ∧ j<2))) i j with h|h|h
  · subst j; exact diag i
  · exact (kill i j h).1
  · exact (kill j i h).2


def slots (s : Slot n) : FieldAt n := pos s.1 s.2

private theorem test_transfer {K : Type} [Field K] (a b : J → Fin n) (p : Slot n → R)
    (f : R →+* ℚ) (g : R →+* K) (inj : Function.Injective g)
    (q : Slot n → ℚ) (r : Slot n → K)
    (hf : f ∘ p = q) (hg : g ∘ p = r)
    (h : (tests a b q).det ≠ 0) : IsUnit (tests a b r) := by
  have nz : (tests a b p).det ≠ 0 := by
    intro hz
    apply h
    rw [← hf,← mapTests,← RingHom.map_det,hz,map_zero]
  rw [← hg,← mapTests,Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero]
  intro he
  exact nz (inj (he.trans (map_zero _).symm))

/-- The test matrix is invertible on the generic graph, with arbitrary
overlap of the two four-tuples. -/
theorem genericTests (a b : J → Fin n) (h : Lists a b) :
    IsUnit (tests a b slots) := by
  obtain ⟨p,hp⟩ := spec a b h
  exact test_transfer a b (X : Slot n → Poly n) (eval p) (algebraMap (Poly n) (FieldAt n))
    (IsFractionRing.injective (Poly n) (FieldAt n)) p slots (by funext i; simp) rfl hp

variable {K M Z : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup Z] [Module K Z]

theorem twoKillers [FiniteDimensional K M] (dim : Module.finrank K M = 3)
    (a b : Rate K M) : ∃ m : M, m ≠ 0 ∧ a m = 0 ∧ b m = 0 := by
  have ne : LinearMap.ker (a.prod b) ≠ ⊥ := by
    intro he
    have k := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    simp [dim,Module.finrank_prod] at k
  obtain ⟨m,hm,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨m,nz,congrArg Prod.fst hm,congrArg Prod.snd hm⟩

def lift (T : J → Z) (x : J → K) : Z := ∑ i, x i • T i

private theorem liftValue (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (T : J → Z) (x : J → K) (m : M) :
    outer x ⬝ᵥ (fun p => B (T p.1) (T p.2) m) = B (lift T x) (lift T x) m := by
  simp only [dotProduct,Fintype.sum_prod_type,outer,lift,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem liftAdd (T : J → Z) (x y : J → K) :
    lift T (x+y) = lift T x + lift T y := by
  simp only [lift,Pi.add_apply,add_smul,Finset.sum_add_distrib]

private theorem liftUnit (T : J → Z) (i : J) : lift T (unit K i) = T i := by
  simp [lift,unit,Pi.single_apply]


section DimensionBound
variable [Module (FieldAt n) M] [Module (FieldAt n) Z] [FiniteDimensional (FieldAt n) M]

/-- Three independent quadrics through both four-tuples cannot be
singular at every repeated point. The conclusion is stated as a nonzero
motion annihilating all pair coefficients on the chosen tetrahedron. -/
theorem eight (a b : J → Fin n) (h : Lists a b) (T : J → Z)
    (B : Z →ₗ[FieldAt n] Z →ₗ[FieldAt n] Rate (FieldAt n) M)
    (sym : ∀ x y, B x y = B y x) (dim : Module.finrank (FieldAt n) M = 3)
    (A C : J → Z)
    (hA : ∀ i, A i = lift T (bary (pos (a i))))
    (hC : ∀ i, C i = lift T (bary (pos (b i))))
    (qa : ∀ i, B (A i) (A i) = 0)
    (qb : ∀ i, B (C i) (C i) = 0)
    (sing : ∀ i, b i = a i → ∀ z, B (A i) z = 0) :
    ∃ m : M, m ≠ 0 ∧ ∀ i j, B (T i) (T j) m = 0 := by
  let r (i j : J) := B (T i + T j) (T i + T j)
  obtain ⟨m,nm,h02,h13⟩ := twoKillers dim (r 0 2) (r 1 3)
  let w := fun p : Pair => B (T p.1) (T p.2) m
  have value (x : J → FieldAt n) : outer x ⬝ᵥ w = B (lift T x) (lift T x) m :=
    liftValue B T x m
  have aux (i j : J) (e : j = i+2 ∧ i < 2) : r i j m = 0 := by
    rcases (by decide : ∀ i j : J, j = i+2 ∧ i < 2 → (i=0 ∧ j=2) ∨ (i=1 ∧ j=3)) i j e with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h02
    · exact h13
  have row (i j : J) : tests a b slots (i,j) ⬝ᵥ w = 0 := by
    rw [testsRow]
    split_ifs with e e1 e2
    · rw [value]
      change B (lift T (bary (pos (a i)))) (lift T (bary (pos (a i)))) m = 0
      rw [← hA,qa,LinearMap.zero_apply]
    · rw [value]
      unfold sample
      split_ifs with eq
      · rw [liftAdd]
        change B (lift T (bary (pos (a i))) + lift T (bary (pos (a (i+1))))) _ m = 0
        simp only [slots]
        rw [← hA,← hA,map_add B,LinearMap.add_apply,sing i eq,zero_add,
          map_add,sym _ (A i),sing i eq,qa,add_zero,LinearMap.zero_apply]
      · change B (lift T (bary (pos (b i)))) (lift T (bary (pos (b i)))) m = 0
        rw [← hC,qb,LinearMap.zero_apply]
    · rw [value,liftAdd,liftUnit,liftUnit]
      exact aux i j e2
    · rw [value3]
      exact sub_eq_zero.mpr (DFunLike.congr_fun (sym _ _) m)
  have eq : w = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr (genericTests a b h)
    rw [Matrix.mulVec_zero]
    exact funext fun ij => row ij.1 ij.2
  exact ⟨m,nm,fun i j => congrFun eq (i,j)⟩

end DimensionBound


section Stacked
variable [FiniteDimensional K M]

/-- Two extending directions, independent under a pair of rate tests,
and any direction with nonzero diagonal test form a coordinate frame.
This proves both the rank lower bound and the parallelism of all rows
vanishing on the two extending directions. -/
theorem stacked (dim : Module.finrank K M = 3)
    (a b q : Rate K M) (m n : M) (det : a m * b n ≠ a n * b m)
    (qm : q m = 0) (qn : q n = 0) (nq : q ≠ 0) :
    (∀ z, a z = 0 → b z = 0 → q z = 0 → z = 0) ∧
    (∀ d : Rate K M, d m = 0 → d n = 0 →
      ∀ u v, q u * d v = q v * d u) := by
  obtain ⟨w,nw⟩ : ∃ w, q w ≠ 0 := by
    by_contra! bad
    exact nq (LinearMap.ext bad)
  let T : (K × K × K) →ₗ[K] M := {
    toFun := fun x => x.1 • m + x.2.1 • n + x.2.2 • w
    map_add' := by
      intro x y
      simp only [Prod.fst_add,Prod.snd_add,add_smul]
      abel
    map_smul' := by
      intro c x
      simp [smul_add,mul_smul]
  }
  have unique (r s t : K) (ha : a (r • m + s • n + t • w) = 0)
      (hb : b (r • m + s • n + t • w) = 0)
      (hq : q (r • m + s • n + t • w) = 0) : r = 0 ∧ s = 0 ∧ t = 0 := by
    simp only [map_add,map_smul,qm,qn,smul_zero,zero_add,smul_eq_mul,mul_zero] at hq
    have ht := (mul_eq_zero.mp hq).resolve_right nw
    subst t
    simp only [zero_smul,add_zero,map_add,map_smul,smul_eq_mul] at ha hb
    have ne := sub_ne_zero.mpr det
    refine ⟨?_,?_,rfl⟩
    · apply mul_left_cancel₀ ne
      linear_combination b n * ha - a n * hb
    · apply mul_left_cancel₀ ne
      linear_combination a m * hb - b m * ha
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨r,s,t⟩ h
    change r • m + s • n + t • w = 0 at h
    obtain ⟨rfl,rfl,rfl⟩ := unique r s t (by rw [h,map_zero]) (by rw [h,map_zero])
      (by rw [h,map_zero])
    rfl
  have eq : Module.finrank K (K × K × K) = Module.finrank K M := by
    simp [dim,Module.finrank_prod]
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
  constructor
  · intro z az bz qz
    obtain ⟨⟨r,s,t⟩,rfl⟩ := onto z
    obtain ⟨rfl,rfl,rfl⟩ := unique r s t az bz qz
    exact map_zero T
  · intro d dm dn u v
    obtain ⟨⟨r,s,t⟩,rfl⟩ := onto u
    obtain ⟨⟨r',s',t'⟩,rfl⟩ := onto v
    simp [T,qm,qn,dm,dn]
    ring

variable [CharZero K]

/-- Two nonzero values of the putative linear factor would make two
columns of the linear row zero. Its other two columns then have a
nontrivial common kernel. -/
theorem linearRowZero (dim : Module.finrank K M = 3)
    (B : Z →ₗ[K] Z →ₗ[K] Rate K M) (D : Z →ₗ[K] Rate K M)
    (sym : ∀ x y, B x y = B y x) (rich : TwoDirections B)
    (full : ∀ m, (∀ x y, B x y m = 0) → m = 0)
    (A : Basis J K Z) (diag : ∀ i, B (A i) (A i) = 0)
    (noTriangle : ∀ k : J, ∃ i j, i ≠ k ∧ j ≠ k ∧ B (A i) (A j) ≠ 0)
    (wed : WedgeZero B D) : D = 0 := by
  by_contra ne
  obtain ⟨f,hf⟩ := wedgeFactor B D sym rich wed ne
  have off (i : J) (hi : f (A i) ≠ 0) : D (A i) = 0 := by
    ext m
    have h := hf (A i) (A i) m
    rw [diag,LinearMap.zero_apply] at h
    exact (mul_eq_zero.mp (show f (A i) * D (A i) m = 0 by linear_combination -h/2)).resolve_left hi
  have other (k : J) : ∃ i : J, i ≠ k ∧ f (A i) ≠ 0 := by
    obtain ⟨i,j,ik,jk,nz⟩ := noTriangle k
    by_cases hi : f (A i) = 0
    · refine ⟨j,jk,fun hj => nz ?_⟩
      ext m
      have h := hf (A i) (A j) m
      rw [hi,hj] at h
      change B (A i) (A j) m = 0
      linear_combination h/2
    exact ⟨i,ik,hi⟩
  obtain ⟨i,_,hi⟩ := other 0
  obtain ⟨j,ji,hj⟩ := other i
  have card : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem (by simp [ji] : j ∈ Finset.univ.erase i),
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  obtain ⟨k,l,_,kl⟩ := Finset.card_eq_two.mp card
  obtain ⟨m,nm,hk,hl⟩ := twoKillers dim (D (A k)) (D (A l))
  have vanish (z : Z) : D z m = 0 := by
    have act (t : J) : D (A t) m = 0 := by
      by_cases ti : t = i
      · rw [ti,off i hi,LinearMap.zero_apply]
      by_cases tj : t = j
      · rw [tj,off j hj,LinearMap.zero_apply]
      have ht : t ∈ (Finset.univ.erase i).erase j := by simp [ti,tj]
      rw [kl] at ht
      rcases (show t = k ∨ t = l by simpa using ht) with rfl|rfl
      · exact hk
      · exact hl
    rw [← A.sum_repr z]
    simp [map_sum,LinearMap.sum_apply,LinearMap.smul_apply,act]
  apply nm
  apply full m
  intro x y
  have h := hf x y m
  rw [vanish,vanish] at h
  linear_combination h/2

end Stacked


section Fresh
variable {F : Type} [Field F] [Algebra F K] [CharZero K]

private theorem chart (E : Basis J K Z)
    (H : Z → Prop) (finite : ∀ x : Fin 3 → K, H (lift E (bary x)))
    (scale : ∀ z (t : K), H z → H (t • z))
    (interp : ∀ z v, H (z+v) → H (z-v) → H (z+v+v) → H (z-v-v) → H z) :
    ∀ z, H z := by
  let f : Z →ₗ[K] K := ∑ i, E.coord i
  have act (z : Z) : f z = ∑ i, E.repr z i := by
    simp [f,LinearMap.sum_apply,Basis.coord_apply]
  have reg (z : Z) (nz : f z ≠ 0) : H z := by
    let t (i : J) := E.repr z i / f z
    let x := fun j : Fin 3 => t j.succ
    have ht : ∑ i, t i = 1 := by
      unfold t
      simp only [div_eq_mul_inv,← Finset.sum_mul,← act,mul_inv_cancel₀ nz]
    have hx : bary x = t := by
      funext i
      cases i using Fin.cases
      · rw [Fin.sum_univ_succ] at ht
        simp only [bary,x,Fin.cons_zero]
        linear_combination -ht
      · simp [bary,x]
    have eq : f z • lift E (bary x) = z := by
      rw [hx,lift,Finset.smul_sum]
      simp only [smul_smul,t,mul_div_cancel₀ _ nz,E.sum_repr]
    exact eq ▸ scale _ (f z) (finite x)
  intro z
  by_cases hz : f z = 0
  · have hv : f (E 0) = 1 := by simp [act,Finsupp.single_apply]
    apply interp z (E 0) <;> apply reg <;>
      simp only [map_add,map_sub,hz,hv] <;> norm_num
  exact reg z hz

variable {O : Type}

def OldQ (φ : F →+* K) (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (E : Basis J K Z) (U : Basis O K M) : Prop :=
  ∀ m : O, ∃ t : J → J → F, ∀ i j, φ (t i j) = B (E i) (E j) (U m)

def OldD (φ : F →+* K) (D : Z →ₗ[K] Rate K M)
    (E : Basis J K Z) (U : Basis O K M) : Prop :=
  ∀ m : O, ∃ t : J → F, ∀ i, φ (t i) = D (E i) (U m)

omit [CharZero K] in
private theorem quadraticPoly (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (E : Basis J K Z) (U : Basis O K M) (old : OldQ (algebraMap F K) B E U)
    (m : O) : ∃ q : MvPolynomial (Fin 3) F, ∀ x : Fin 3 → K,
      aeval x q = B (lift E (bary x)) (lift E (bary x)) (U m) := by
  obtain ⟨t,ht⟩ := old m
  let y : J → MvPolynomial (Fin 3) F := bary X
  refine ⟨∑ i, y i * ∑ j, y j * C (t i j), fun x => ?_⟩
  have hy (i : J) : aeval x (y i) = bary x i := by
    cases i using Fin.cases <;> simp [y,bary]
  simp only [map_sum,map_mul,hy,aeval_C,ht,lift,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [CharZero K] in
private theorem linearPoly (D : Z →ₗ[K] Rate K M)
    (E : Basis J K Z) (U : Basis O K M) (old : OldD (algebraMap F K) D E U)
    (m : O) : ∃ q : MvPolynomial (Fin 3) F, ∀ x : Fin 3 → K,
      aeval x q = D (lift E (bary x)) (U m) := by
  obtain ⟨t,ht⟩ := old m
  let y : J → MvPolynomial (Fin 3) F := bary X
  refine ⟨∑ i, y i * C (t i), fun x => ?_⟩
  have hy (i : J) : aeval x (y i) = bary x i := by
    cases i using Fin.cases <;> simp [y,bary]
  simp only [map_sum,map_mul,hy,aeval_C,ht,lift,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem vanishDiagonal (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (E : Basis J K Z) (U : Basis O K M) (old : OldQ (algebraMap F K) B E U)
    (x : Fin 3 → K) (fresh : AlgebraicIndependent F x)
    (h : B (lift E (bary x)) (lift E (bary x)) = 0) (z : Z) : B z z = 0 := by
  apply U.ext
  intro m
  obtain ⟨q,hq⟩ := quadraticPoly B E U old m
  have h0 : q = 0 := fresh.eq_zero_of_aeval_eq_zero _ (by rw [hq,h,LinearMap.zero_apply])
  change B z z (U m) = 0
  apply chart E (fun t => B t t (U m) = 0) _ _ _ z
  · intro y
    rw [← hq,h0,map_zero]
  · intro t c ht
    simp [LinearMap.smul_apply,ht]
  · intro t v a b c d
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at a b c d
    linear_combination (4*a + 4*b - c - d)/6

theorem freshNonzero (B : Z →ₗ[K] Z →ₗ[K] Rate K M)
    (E : Basis J K Z) (U : Basis O K M) (old : OldQ (algebraMap F K) B E U)
    (x : Fin 3 → K) (fresh : AlgebraicIndependent F x) (rich : TwoDirections B) :
    B (lift E (bary x)) (lift E (bary x)) ≠ 0 := by
  intro h
  have all := vanishDiagonal B E U old x fresh h
  obtain ⟨s,t,m,n,det⟩ := rich
  simp [all] at det


set_option maxHeartbeats 900000 in
theorem freshWedge (B : Z →ₗ[K] Z →ₗ[K] Rate K M) (D : Z →ₗ[K] Rate K M)
    (E : Basis J K Z) (U : Basis O K M) (qb : OldQ (algebraMap F K) B E U)
    (ld : OldD (algebraMap F K) D E U)
    (x : Fin 3 → K) (fresh : AlgebraicIndependent F x)
    (parallel : ∀ m n, B (lift E (bary x)) (lift E (bary x)) m * D (lift E (bary x)) n =
      B (lift E (bary x)) (lift E (bary x)) n * D (lift E (bary x)) m) :
    WedgeZero B D := by
  have onBasis (z : Z) (i j : O) :
      B z z (U i) * D z (U j) = B z z (U j) * D z (U i) := by
    obtain ⟨qi,hi⟩ := quadraticPoly B E U qb i
    obtain ⟨qj,hj⟩ := quadraticPoly B E U qb j
    obtain ⟨di,ei⟩ := linearPoly D E U ld i
    obtain ⟨dj,ej⟩ := linearPoly D E U ld j
    have eq : qi * dj = qj * di := by
      apply fresh
      rw [map_mul,map_mul,hi,hj,ei,ej]
      exact parallel _ _
    apply chart E (fun z => B z z (U i) * D z (U j) = B z z (U j) * D z (U i)) _ _ _ z
    · intro t
      rw [← hi,← hj,← ei,← ej,← map_mul,← map_mul,eq]
    · intro t c ht
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
      linear_combination c^3 * ht
    · intro t v a b c d
      simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at a b c d
      linear_combination (4*a + 4*b - c - d)/6
  intro z m n
  have mid (i : O) : B z z (U i) * D z n = B z z n * D z (U i) := by
    have h : B z z (U i) • D z = D z (U i) • B z z := by
      apply U.ext
      intro j
      simp only [LinearMap.smul_apply,smul_eq_mul]
      rw [onBasis z i j,mul_comm]
    rw [mul_comm (B z z n)]
    exact DFunLike.congr_fun h n
  have h : D z n • B z z = B z z n • D z := by
    apply U.ext
    intro i
    simp only [LinearMap.smul_apply,smul_eq_mul]
    rw [mul_comm,mid]
  rw [mul_comm (B z z m)]
  exact DFunLike.congr_fun h m

end Fresh


section Rebase

variable {F O : Type} [Field F] (φ : F →+* K)

/-- An old-field tetrahedron has an inverse matrix over the old field.
It suffices to know that the four columns are a basis over K. -/
theorem rebase (E A : Basis J K Z) (r : J → J → F)
    (rep : ∀ i, A i = lift E (φ ∘ r i)) :
    ∃ c : J → J → F, ∀ j, E j = lift A (φ ∘ c j) := by
  let T : (J → F) →ₗ[F] (J → F) := {
    toFun := fun x => ∑ i, x i • r i
    map_add' := by
      intro x y
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      simp [Finset.smul_sum,mul_smul]
  }
  have act (x : J → F) : lift A (φ ∘ x) = lift E (φ ∘ (T x)) := by
    unfold lift
    simp only [rep,lift,Function.comp_apply,Finset.smul_sum,smul_smul,
      T,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,map_sum,map_mul,Finset.sum_smul]
    rw [Finset.sum_comm]
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have zero : lift A (φ ∘ x) = 0 := by rw [act,hx]; simp [lift]
    have eq := Fintype.linearIndependent_iff.mp A.linearIndependent (φ ∘ x) zero
    funext i
    exact φ.injective ((eq i).trans (map_zero _).symm)
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj
  choose f hf using onto
  refine ⟨fun j => f (unit F j),fun j => ?_⟩
  rw [act,hf]
  have eq : φ ∘ unit F j = unit K j := by
    funext i
    simp [unit,Pi.single_apply]
  rw [eq,liftUnit]

theorem rebaseQ (B : Z →ₗ[K] Z →ₗ[K] Rate K M) (E A : Basis J K Z) (U : Basis O K M)
    (c : J → J → F) (hc : ∀ j, E j = lift A (φ ∘ c j)) (old : OldQ φ B A U) :
    OldQ φ B E U := by
  intro m
  obtain ⟨t,ht⟩ := old m
  refine ⟨fun i j => ∑ k, c j k * ∑ l, c i l * t l k,fun i j => ?_⟩
  rw [hc i,hc j]
  simp only [lift,Function.comp_apply,map_sum,map_mul,ht,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem rebaseD (D : Z →ₗ[K] Rate K M) (E A : Basis J K Z) (U : Basis O K M)
    (c : J → J → F) (hc : ∀ j, E j = lift A (φ ∘ c j)) (old : OldD φ D A U) :
    OldD φ D E U := by
  intro m
  obtain ⟨t,ht⟩ := old m
  refine ⟨fun i => ∑ k, c i k * t k,fun i => ?_⟩
  rw [hc i]
  simp only [lift,Function.comp_apply,map_sum,map_mul,ht,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]

end Rebase


section Diagonal

variable {F O : Type} [Field F] [Algebra F K] [CharZero K] [FiniteDimensional K M]

/-- When the two extending directions have independent pair rates, the
three-space of motions acts faithfully on the mixed coefficients of the
quadratic and every stacked linear row vanishes identically. -/
theorem diagonal (dim : Module.finrank K M = 3)
    (E A : Basis J K Z) (U : Basis O K M)
    (r : J → J → F) (rep : ∀ i, A i = lift E (algebraMap F K ∘ r i))
    (B : Z →ₗ[K] Z →ₗ[K] Rate K M) (D : J → Z →ₗ[K] Rate K M)
    (old : OldQ (algebraMap F K) B A U) (od : ∀ i, OldD (algebraMap F K) (D i) A U)
    (sym : ∀ x y, B x y = B y x) (qa : ∀ i, B (A i) (A i) = 0)
    (noTri : ∀ k : J, ∃ i j, i ≠ k ∧ j ≠ k ∧ B (A i) (A j) ≠ 0)
    (x : Fin 3 → K) (fresh : AlgebraicIndependent F x) (z : Z) (hz : z = lift E (bary x))
    (m n : M) (rank : ∃ s t u w, B s t m * B u w n ≠ B s t n * B u w m)
    (qm : B z z m = 0) (qn : B z z n = 0)
    (dm : ∀ i, D i z m = 0) (dn : ∀ i, D i z n = 0) :
    (∀ v, (∀ s t, B s t v = 0) → v = 0) ∧ (∀ i, D i = 0) := by
  subst z
  obtain ⟨s,t,u,w,det⟩ := rank
  have rich := independentDiagonal (fun z : Z => z) B sym ⟨s,t,u,w,m,n,det⟩
  obtain ⟨c,hc⟩ := rebase (algebraMap F K) E A r rep
  have qb := rebaseQ _ B E A U c hc old
  have nq := freshNonzero B E U qb x fresh rich
  obtain ⟨detect,parallel⟩ := stacked dim (B s t) (B u w) _ m n det qm qn nq
  have full (v : M) (h : ∀ s t, B s t v = 0) : v = 0 :=
    detect v (h s t) (h u w) (h _ _)
  refine ⟨full,fun i => ?_⟩
  have ld := rebaseD _ (D i) E A U c hc (od i)
  have wed := freshWedge B (D i) E U qb ld x fresh (parallel _ (dm i) (dn i))
  exact linearRowZero dim B (D i) sym rich full A qa noTri wed

end Diagonal

/-- The interpolation matrix is encoded as N(x,y) = xᵀ M y. Its
symmetric part is the polarization of the interpolated quadratic. -/
def polar (N : Z →ₗ[K] Z →ₗ[K] Rate K M) : Z →ₗ[K] Z →ₗ[K] Rate K M :=
  N + N.flip

/-- V(i)(z) evaluates the velocity at the i-th second neighbor against
z. Adding the proposed velocity at the moving vertex gives its bar. -/
def testRow (N : Z →ₗ[K] Z →ₗ[K] Rate K M) (C : J → Z)
    (V : J → Z →ₗ[K] Rate K M) (i : J) : Z →ₗ[K] Rate K M := V i + N (C i)

theorem polarApply (N : Z →ₗ[K] Z →ₗ[K] Rate K M) (x y : Z) :
    polar N x y = N x y + N y x := rfl

theorem testApply (N : Z →ₗ[K] Z →ₗ[K] Rate K M) (C : J → Z)
    (V : J → Z →ₗ[K] Rate K M) (i : J) (x : Z) :
    testRow N C V i x = V i x + N (C i) x := rfl

/-- Consequences of vanishing stacked linear rows. -/
theorem overlap (N : Z →ₗ[K] Z →ₗ[K] Rate K M) (A C : J → Z)
    (V : J → Z →ₗ[K] Rate K M) (self : ∀ i, V i (C i) = 0)
    (agree : ∀ i, C i = A i → ∀ z, V i z = N z (A i))
    (van : ∀ i, testRow N C V i = 0) :
    (∀ i, polar N (C i) (C i) = 0) ∧
    (∀ i, C i = A i → ∀ z, polar N (A i) z = 0) := by
  constructor
  · intro i
    have h := DFunLike.congr_fun (van i) (C i)
    rw [testApply,self,zero_add,LinearMap.zero_apply] at h
    rw [polarApply,h,add_zero]
  · intro i e z
    have h := DFunLike.congr_fun (van i) z
    rw [testApply,agree i e,e,LinearMap.zero_apply] at h
    rw [polarApply,add_comm,h]


def interpolate (A : Basis J K Z) (W : J → Z →ₗ[K] Rate K M) :
    Z →ₗ[K] Z →ₗ[K] Rate K M := (A.constr K W).flip

theorem interpolate_apply (A : Basis J K Z) (W : J → Z →ₗ[K] Rate K M)
    (z : Z) (i : J) : interpolate A W z (A i) = W i z := by
  simp [interpolate]

/-- The two velocity lists are exactly the inputs used by the stack.
All rates involving a neighbor of the first list are old. It is enough
to know this on an old basis of the three-motion space. -/
structure StackData {O F : Type} [Field F] (φ : F →+* K)
    (A : Basis J K Z) (C : J → Z) (U : Basis O K M)
    (W V : J → Z →ₗ[K] Rate K M) : Prop where
  selfA : ∀ i, W i (A i) = 0
  selfC : ∀ i, V i (C i) = 0
  agree : ∀ i, C i = A i → V i = W i
  oldA : ∀ o i j, (W j (A i) + W i (A j)) (U o) ∈ Set.range φ
  oldC : ∀ o i j, (V j (A i) + W i (C j)) (U o) ∈ Set.range φ
  noTri : ∀ k : J, ∃ i j, i ≠ k ∧ j ≠ k ∧ W j (A i) + W i (A j) ≠ 0

/-- The defining property of the two extending motions. Each is
interpolated at z, satisfies the diagonal equation there and the four
bars to C. Their pair rates have a nonzero two-by-two minor. -/
structure Extensions (A : Basis J K Z) (C : J → Z)
    (W V : J → Z →ₗ[K] Rate K M) (z : Z) (m n : M) : Prop where
  diagM : interpolate A W z z m = 0
  diagN : interpolate A W z z n = 0
  barsM : ∀ i, V i z m + interpolate A W (C i) z m = 0
  barsN : ∀ i, V i z n + interpolate A W (C i) z n = 0
  rates : ∃ s t u w, polar (interpolate A W) s t m * polar (interpolate A W) u w n ≠
    polar (interpolate A W) s t n * polar (interpolate A W) u w m

section Conclusion
variable {F O : Type} [Field F] [Algebra F K] [CharZero K] [FiniteDimensional K M]

theorem stackConclusion (dim : Module.finrank K M = 3)
    (E A : Basis J K Z) (C : J → Z) (U : Basis O K M)
    (r : J → J → F) (rep : ∀ i, A i = lift E (algebraMap F K ∘ r i))
    (W V : J → Z →ₗ[K] Rate K M)
    (data : StackData (algebraMap F K) A C U W V)
    (x : Fin 3 → K) (fresh : AlgebraicIndependent F x) (z : Z) (hz : z = lift E (bary x))
    (m n : M) (ext : Extensions A C W V z m n) :
    ∃ B : Z →ₗ[K] Z →ₗ[K] Rate K M,
      (∀ s t, B s t = B t s) ∧ (∀ v, (∀ s t, B s t v = 0) → v = 0) ∧
      (∀ i, B (A i) (A i) = 0) ∧ (∀ i, B (C i) (C i) = 0) ∧
      (∀ i, C i = A i → ∀ s, B (A i) s = 0) := by
  let N := interpolate A W
  let B := polar N
  let D := testRow N C V
  have qa (i j : J) : B (A i) (A j) = W j (A i) + W i (A j) := by
    simp [N,B,polarApply,interpolate_apply]
  have qa0 (i : J) : B (A i) (A i) = 0 := by rw [qa,data.selfA,add_zero]
  have old : OldQ (algebraMap F K) B A U := by
    intro o
    choose r hr using data.oldA o
    exact ⟨r,fun i j => by rw [qa]; exact hr i j⟩
  have od (j : J) : OldD (algebraMap F K) (D j) A U := by
    intro o
    choose r hr using fun i => data.oldC o i j
    exact ⟨r,fun i => by simp only [D,N,testApply,interpolate_apply]; exact hr i⟩
  have sym (s t : Z) : B s t = B t s := by rw [show B = polar N from rfl,polarApply,polarApply,add_comm]
  have noTri (k : J) : ∃ i j, i ≠ k ∧ j ≠ k ∧ B (A i) (A j) ≠ 0 := by
    simpa only [qa] using data.noTri k
  have qm : B z z m = 0 := by simp [B,N,polarApply,ext.diagM]
  have qn : B z z n = 0 := by simp [B,N,polarApply,ext.diagN]
  obtain ⟨full,van⟩ := diagonal dim E A U r rep B D old od sym qa0 noTri
    x fresh z hz m n ext.rates qm qn ext.barsM ext.barsN
  have agree (i : J) (e : C i = A i) (s : Z) : V i s = N s (A i) := by
    rw [data.agree i e]
    exact (interpolate_apply A W s i).symm
  obtain ⟨qb,sing⟩ := overlap N A C V data.selfC agree van
  exact ⟨B,sym,full,qa0,qb,sing⟩

end Conclusion


attribute [local instance] Midpoint.charZero

/-- The adjacent-low contradiction for a generic set of labels.
The coefficient field F only needs to contain the coordinates of A and
the indicated old pair rates, and leave the three entries of v fresh. -/
theorem contradiction {F O : Type} [Field F] [Algebra F (FieldAt n)]
    [Module (FieldAt n) M] [Module (FieldAt n) Z] [FiniteDimensional (FieldAt n) M]
    (dim : Module.finrank (FieldAt n) M = 3)
    (a b : J → Fin n) (lists : Lists a b)
    (E A : Basis J (FieldAt n) Z) (C : J → Z) (U : Basis O (FieldAt n) M)
    (hA : ∀ i, A i = lift E (bary (pos (a i))))
    (hC : ∀ i, C i = lift E (bary (pos (b i))))
    (r : J → J → F) (rep : ∀ i, A i = lift E (algebraMap F (FieldAt n) ∘ r i))
    (W V : J → Z →ₗ[FieldAt n] Rate (FieldAt n) M)
    (data : StackData (algebraMap F (FieldAt n)) A C U W V)
    (v : Fin n) (fresh : AlgebraicIndependent F (pos v)) (z : Z)
    (hz : z = lift E (bary (pos v)))
    (m t : M) (ext : Extensions A C W V z m t) : False := by
  obtain ⟨B,sym,full,qa,qb,sing⟩ := stackConclusion dim E A C U r rep W V data
    (pos v) fresh z hz m t ext
  have over (i : J) (hi : b i = a i) := sing i (by rw [hC,hA,hi])
  obtain ⟨s,ns,h⟩ := eight a b lists E B sym dim A C hA hC qa qb over
  apply ns
  apply full
  intro x y
  rw [← E.sum_repr x,← E.sum_repr y]
  simp [map_sum,LinearMap.sum_apply,LinearMap.smul_apply,h]



end Graver.Stack

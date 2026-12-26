import Graver.Frame.Adjacent
import Graver.Spokes.Shared

/-! Generic quadrics through a tetrahedron, with some prescribed mixed
products. Assign each additional label to the midpoint of a different
free pair. At that specialization every remaining coefficient is read
off directly. -/
noncomputable section
namespace Graver.Recipients
open Stack Spatial Generic Module Finset Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

private def col (p : Slot n → R) (i : Fin n) := bary (fun k => p (i,k))

private def matrix (a : J → Fin n) (F : Finset Stack.Pair) (b : F → Fin n)
    (p : Slot n → R) : Matrix Stack.Pair Stack.Pair R := Matrix.of fun e =>
  if e.1 = e.2 then outer (col p (a e.1))
  else if e.1 < e.2 then
    if h : e ∈ F then outer (col p (b ⟨e,h⟩))
    else fun t => col p (a e.1) t.1 * col p (a e.2) t.2
  else Stack.skew R e.1 e.2

private theorem matrix_row (a : J → Fin n) (F : Finset Stack.Pair) (b : F → Fin n)
    (p : Slot n → R) (i j : J) : matrix a F b p (i,j) =
    if i = j then outer (col p (a i))
    else if i < j then
      if h : (i,j) ∈ F then outer (col p (b ⟨(i,j),h⟩))
      else fun t => col p (a i) t.1 * col p (a j) t.2
    else Stack.skew R i j := rfl

private theorem mapCol (f : R →+* S) (p : Slot n → R) (a : Fin n) (i : J) :
    f (col p a i) = col (f ∘ p) a i := by
  cases i using Fin.cases <;> simp [col,bary,Function.comp_def]

private theorem mapMatrix (f : R →+* S) (a : J → Fin n) (F : Finset Stack.Pair)
    (b : F → Fin n) (p : Slot n → R) :
    f.mapMatrix (matrix a F b p) = matrix a F b (f ∘ p) := by
  ext e k
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,matrix,Matrix.of_apply]
  split_ifs <;> simp [Stack.outer,Stack.skew,Pi.single_apply,mapCol]

private def mid (e : Stack.Pair) : J → ℚ :=
  (2:ℚ)⁻¹ • (Stack.unit ℚ e.1 + Stack.unit ℚ e.2)

private theorem recover (x : J → ℚ) (h : ∑ i, x i = 1) :
    bary (fun j => x j.succ) = x := by
  funext i
  cases i using Fin.cases
  · rw [Fin.sum_univ_succ] at h
    simp only [bary,Fin.cons_zero]
    linear_combination -h
  · simp [bary]

private theorem sample {a : J → Fin n} {F : Finset Stack.Pair} {b : F → Fin n}
    (inj : Function.Injective a) (diff : ∀ i e, a i ≠ b e) (ib : Function.Injective b) :
    ∃ p : Slot n → ℚ, (∀ i, col p (a i) = Stack.unit ℚ i) ∧
      ∀ e : F, col p (b e) = mid e.val := by
  let f := Sum.elim a b
  have hf : Function.Injective f := by
    rintro (i|e) (j|d) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (diff i d eq).elim
    · exact (diff j e eq.symm).elim
    · exact congrArg Sum.inr (ib eq)
  let y : J ⊕ ↥F → J → ℚ := Sum.elim (Stack.unit ℚ) (fun e => mid e.val)
  let w := Function.extend f y 0
  refine ⟨fun s => w s.1 s.2.succ,fun i => ?_,fun e => ?_⟩
  · have eq : w (a i) = Stack.unit ℚ i := hf.extend_apply y 0 (.inl i)
    simp only [col,eq]
    exact recover _ (by simp [Stack.unit,Pi.single_apply])
  · have eq : w (b e) = mid e.val := hf.extend_apply y 0 (.inr e)
    simp only [col,eq]
    apply recover
    simp [mid,Stack.unit,Pi.single_apply,Finset.sum_add_distrib,← Finset.mul_sum]
    norm_num

private theorem single_dot (i j : J) (x : Stack.Pair → ℚ) :
    (fun p : Stack.Pair => Stack.unit ℚ i p.1 * Stack.unit ℚ j p.2) ⬝ᵥ x = x (i,j) := by
  simp [dotProduct,Stack.unit,Pi.single_apply,Fintype.sum_prod_type,ite_mul,mul_ite]

private theorem mid_dot (e : Stack.Pair) (x : Stack.Pair → ℚ) :
    Stack.outer (mid e) ⬝ᵥ x =
      (2:ℚ)⁻¹ ^ 2 * (x (e.1,e.1) + x e + x e.swap + x (e.2,e.2)) := by
  let t (i j : J) := fun p : Stack.Pair => Stack.unit ℚ i p.1 * Stack.unit ℚ j p.2
  have eq : Stack.outer (mid e) = (2:ℚ)⁻¹ ^ 2 •
      (t e.1 e.1 + t e.1 e.2 + t e.2 e.1 + t e.2 e.2) := by
    funext p
    simp [Stack.outer,mid,t]
    ring
  rw [eq,smul_dotProduct,add_dotProduct,add_dotProduct,add_dotProduct]
  simp only [t,single_dot,smul_eq_mul,Prod.swap]

private theorem sample_unit {a : J → Fin n} {F : Finset Stack.Pair} {b : F → Fin n}
    (inj : Function.Injective a) (diff : ∀ i e, a i ≠ b e) (ib : Function.Injective b) :
    ∃ p : Slot n → ℚ, IsUnit (matrix a F b p) := by
  obtain ⟨p,pa,pb⟩ := sample inj diff ib
  refine ⟨p,?_⟩
  rw [← Matrix.mulVec_injective_iff_isUnit]
  suffices ∀ x, (matrix a F b p) *ᵥ x = 0 → x = 0 by
    intro x y h
    exact sub_eq_zero.mp (this _ (by rw [mulVec_sub,h,sub_self]))
  intro x hx
  have row (i j : J) : matrix a F b p (i,j) ⬝ᵥ x = 0 := congrFun hx (i,j)
  have diag (i : J) : x (i,i) = 0 := by
    have eq := row i i
    simp only [matrix_row,if_pos rfl,pa] at eq
    exact (single_dot i i x).symm.trans eq
  have sym (i j : J) (lt : i < j) : x (j,i) = x (i,j) := by
    have eq := row j i
    simp only [matrix_row,if_neg lt.ne',if_neg (not_lt.mpr lt.le)] at eq
    rw [Stack.skew,sub_dotProduct] at eq
    exact sub_eq_zero.mp (by simpa [Pi.single_apply,dotProduct] using eq)
  have upper (i j : J) (lt : i < j) : x (i,j) = 0 := by
    have eq := row i j
    simp only [matrix_row,if_neg lt.ne,if_pos lt] at eq
    by_cases h : (i,j) ∈ F
    · rw [dif_pos h,pb,mid_dot] at eq
      simp only [Prod.swap,diag,sym _ _ lt] at eq
      linarith
    · rw [dif_neg h,pa,pa,single_dot] at eq
      exact eq
  funext e
  obtain ⟨i,j⟩ := e
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact upper i j lt
  · exact diag i
  · exact (sym j i gt).trans (upper j i gt)

theorem generic_squares {a : J → Fin n} {F : Finset Stack.Pair} {b : F → Fin n}
    (inj : Function.Injective a) (diff : ∀ i e, a i ≠ b e) (ib : Function.Injective b) :
    IsUnit (matrix a F b (Stack.slots (n:=n))) := by
  obtain ⟨p,hp⟩ := sample_unit inj diff ib
  let Y : Slot n → Poly n := X
  let f := algebraMap (Poly n) (FieldAt n)
  have eq : matrix a F b Stack.slots = f.mapMatrix (matrix a F b Y) := by
    rw [mapMatrix]
    rfl
  have ev : (eval p).mapMatrix (matrix a F b Y) = matrix a F b p := by
    rw [mapMatrix]
    simp [Y,Function.comp_def]
  rw [eq,Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero]
  intro hz
  have z := IsFractionRing.injective (Poly n) (FieldAt n) (hz.trans (map_zero f).symm)
  apply (Matrix.isUnit_iff_isUnit_det _ |>.mp hp).ne_zero
  rw [← ev,← (eval p).map_det,z,map_zero]

abbrev Form (n : ℕ) := Col n →ₗ[FieldAt n] Col n →ₗ[FieldAt n] FieldAt n

private theorem product_value (q : Form n) (T : J → Col n)
    (x y : J → FieldAt n) :
    (fun ij : Stack.Pair => x ij.1 * y ij.2) ⬝ᵥ (fun ij => q (T ij.1) (T ij.2)) =
    q (lift T x) (lift T y) := by
  simp only [dotProduct,Fintype.sum_prod_type,lift,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Every additional label can take the place of a distinct missing
mixed test. This also applies to arbitrary choices of the missing pairs. -/
theorem squares_force_zero {a : J → Fin n} {F : Finset Stack.Pair} {b : F → Fin n}
    (inj : Function.Injective a) (diff : ∀ i e, a i ≠ b e) (ib : Function.Injective b)
    (q : Form n) (sym : ∀ i j, q i j = q j i)
    (diag : ∀ i, q (P (a i)) (P (a i)) = 0)
    (extra : ∀ e, q (P (b e)) (P (b e)) = 0)
    (mixed : ∀ i j, i < j → (i,j) ∉ F → q (P (a i)) (P (a j)) = 0) : q = 0 := by
  obtain ⟨T,hT⟩ := tetra_basis n
  let x := fun ij : Stack.Pair => q (T ij.1) (T ij.2)
  have value (i j : Fin n) :
      (fun e : Stack.Pair => col Stack.slots i e.1 * col Stack.slots j e.2) ⬝ᵥ x =
        q (P i) (P j) := by
    rw [hT i,hT j]
    exact product_value q T _ _
  have row (i j : J) : matrix a F b Stack.slots (i,j) ⬝ᵥ x = 0 := by
    rw [matrix_row]
    split_ifs with eq lt he
    · exact (value _ _).trans (diag i)
    · exact (value _ _).trans (extra _)
    · exact (value _ _).trans (mixed i j lt he)
    · rw [Stack.skew,sub_dotProduct]
      simp [dotProduct,Pi.single_apply,x,sym (T i) (T j)]
  have zero : x = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr (generic_squares inj diff ib)
    rw [Matrix.mulVec_zero]
    exact funext fun e => row e.1 e.2
  apply T.ext
  intro i
  apply T.ext
  intro j
  exact congrFun zero (i,j)

/-- Each free pair contributes one coefficient. Every additional
generic diagonal condition removes one coefficient until none remain. -/
theorem dimension_bound {a : J → Fin n} (inj : Function.Injective a)
    (F : Finset Stack.Pair) (B : Finset (Fin n)) (off : ∀ i, a i ∉ B)
    (U : Submodule (FieldAt n) (Form n))
    (sym : ∀ q ∈ U, ∀ i j, q i j = q j i)
    (diag : ∀ q ∈ U, ∀ i, q (P (a i)) (P (a i)) = 0)
    (extra : ∀ q ∈ U, ∀ e ∈ B, q (P e) (P e) = 0)
    (mixed : ∀ q ∈ U, ∀ i j, i < j → (i,j) ∉ F → q (P (a i)) (P (a j)) = 0) :
    finrank (FieldAt n) U ≤ F.card - B.card := by
  obtain ⟨C,cf,hc⟩ := exists_subset_card_eq (s:=F) (min_le_left F.card B.card)
  let e : ↥C ↪ ↥B := Function.Embedding.nonempty_of_card_le
    (by simp [hc] : Fintype.card ↥C ≤ Fintype.card ↥B) |>.some
  let b := fun ij => (e ij).val
  have diff (i : J) (x : C) : a i ≠ b x := fun eq => off i (eq.symm ▸ (e x).property)
  have ib : Function.Injective b := fun _ _ he => e.injective (Subtype.ext he)
  let L : U →ₗ[FieldAt n] ((↥(F \ C)) → FieldAt n) :=
    { toFun := fun q k => q.val (P (a k.val.1)) (P (a k.val.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have li : Function.Injective L := by
    intro u v huv
    apply Subtype.ext
    have hq := U.add_mem u.property (U.smul_mem (-1 : FieldAt n) v.property)
    have zero : u.val + (-1 : FieldAt n) • v.val = 0 := by
      apply squares_force_zero inj diff ib _ (sym _ hq) (diag _ hq)
        (fun x => extra _ hq _ (e x).property)
      intro i j ij out
      by_cases mem : (i,j) ∈ F
      · have hv : u.val (P (a i)) (P (a j)) = v.val (P (a i)) (P (a j)) :=
          congrFun huv ⟨(i,j),mem_sdiff.mpr ⟨mem,out⟩⟩
        simp [hv]
      exact mixed _ hq i j ij mem
    ext x y
    have hh := LinearMap.congr_fun (LinearMap.congr_fun zero x) y
    exact sub_eq_zero.mp (by simpa [← sub_eq_add_neg] using hh)
  have dim := LinearMap.finrank_le_finrank_of_injective li
  rw [Module.finrank_pi,Fintype.card_coe,card_sdiff cf,hc] at dim
  omega

def freePairs (T : Finset J) : Finset Stack.Pair :=
  univ.filter (fun ij => ij.1 < ij.2 ∧ ij.1 ∈ T ∧ ij.2 ∈ T)

set_option maxHeartbeats 700000 in
theorem card_free : ∀ T : Finset J, (freePairs T).card = T.card * (T.card - 1) / 2 := by
  decide

/-- Project away the labels in S, which are singular for all forms.
The remaining free coefficients are the pairs among the other anchors. -/
theorem projected_bound (A S B : Finset (Fin n)) (four : A.card = 4)
    (sub : S ⊆ A) (dis : Disjoint A B) (U : Submodule (FieldAt n) (Form n))
    (sym : ∀ q ∈ U, ∀ i j, q i j = q j i)
    (diag : ∀ q ∈ U, ∀ i ∈ A, q (P i) (P i) = 0)
    (extra : ∀ q ∈ U, ∀ i ∈ B, q (P i) (P i) = 0)
    (sing : ∀ q ∈ U, ∀ i ∈ S, ∀ z, q (P i) z = 0) :
    finrank (FieldAt n) U ≤ (4 - S.card) * (4 - S.card - 1) / 2 - B.card := by
  let e := A.orderIsoOfFin four
  let a : J → Fin n := fun i => (e i).val
  have inj : Function.Injective a := fun _ _ eq => e.injective (Subtype.ext eq)
  let T := univ.filter (fun i => a i ∉ S)
  have im : T.image a = A \ S := by
    ext v
    constructor
    · rintro hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_sdiff.mpr ⟨(e i).property,(mem_filter.mp hi).2⟩
    intro hv
    obtain ⟨ha,ns⟩ := mem_sdiff.mp hv
    obtain ⟨i,h⟩ := e.surjective ⟨v,ha⟩
    have eq : a i = v := congrArg Subtype.val h
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq ▸ ns⟩,eq⟩
  have cnt := congrArg Finset.card im
  rw [card_image_of_injective _ inj,card_sdiff sub,four] at cnt
  rw [← cnt,← card_free]
  apply dimension_bound inj _ _ (fun i => Finset.disjoint_left.mp dis (e i).property)
    _ sym (fun q h i => diag q h _ (e i).property) extra
  intro q h i j lt out
  by_cases hi : a i ∈ S
  · exact sing _ h _ hi _
  by_cases hj : a j ∈ S
  · rw [sym _ h]; exact sing _ h _ hj _
  exact (out (mem_filter.mpr ⟨mem_univ _,lt,mem_filter.mpr ⟨mem_univ _,hi⟩,
    mem_filter.mpr ⟨mem_univ _,hj⟩⟩)).elim

/-- A nonzero quadric through nine distinct generic columns has
nonzero polarization on every distinct pair of those columns. -/
theorem nine_mixed {U : Finset (Fin n)} (nine : U.card = 9)
    (q : Form n) (sym : ∀ i j, q i j = q j i) (nz : q ≠ 0)
    (diag : ∀ i ∈ U, q (P i) (P i) = 0)
    {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) : q (P i) (P j) ≠ 0 := by
  intro zero
  obtain ⟨A,sub,au,four⟩ := exists_subsuperset_card_eq
    (show ({i,j} : Finset (Fin n)) ⊆ U by exact insert_subset hi (singleton_subset_iff.mpr hj))
    (show ({i,j} : Finset (Fin n)).card ≤ 4 by simp [ne]) (by omega)
  let e := A.orderIsoOfFin four
  let a : J → Fin n := fun k => (e k).val
  have inj : Function.Injective a := fun _ _ eq => e.injective (Subtype.ext eq)
  obtain ⟨k,hk⟩ := e.surjective ⟨i,sub (by simp)⟩
  obtain ⟨l,hl⟩ := e.surjective ⟨j,sub (by simp)⟩
  have ki : a k = i := congrArg Subtype.val hk
  have lj : a l = j := congrArg Subtype.val hl
  have kl : k ≠ l := fun eq => ne (ki.symm.trans ((congrArg a eq).trans lj))
  obtain ⟨s,t,lt,hst⟩ : ∃ s t : J, s < t ∧ q (P (a s)) (P (a t)) = 0 := by
    rcases lt_or_gt_of_ne kl with h|h
    · exact ⟨k,l,h,by rw [ki,lj,zero]⟩
    · exact ⟨l,k,h,by rw [ki,lj,sym,zero]⟩
  let F := (freePairs univ).erase (s,t)
  have five : F.card = 5 := by
    unfold F
    rw [card_erase_of_mem (by simp [freePairs,lt]),card_free]
    decide
  let f : ↥F ≃ ↥(U \ A) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,Fintype.card_coe,five,card_sdiff au,nine,four])
  let b := fun x => (f x).val
  have diff (r : J) (x : F) : a r ≠ b x := fun eq =>
    (mem_sdiff.mp (f x).property).2 (by rw [← show a r = (f x).val from eq]; exact (e r).property)
  have ib : Function.Injective b := fun _ _ eq => f.injective (Subtype.ext eq)
  apply nz
  apply squares_force_zero inj diff ib q sym (fun r => diag _ (au (e r).property))
    (fun x => diag _ (mem_sdiff.mp (f x).property).1)
  intro r u hru out
  have eq : (r,u) = (s,t) := by
    exact Classical.byContradiction fun bad => out (mem_erase.mpr ⟨bad,by simp [freePairs,hru]⟩)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact hst

end Graver.Recipients

import Graver.Mover.Derivative
import Graver.Bridge.Existence

/-! # Exterior identities for a pivot and a fixed neighbor -/
noncomputable section
namespace Graver.Mover
open Matrix MvPolynomial Spokes Bridge Isolated Finset
open scoped Classical

variable {n : ℕ} {T : Finset (Fin n)} {A : Family (Edge n)}
  {k l v : Fin n} {ψ : Triple (FieldAt n)} {s : FieldAt n}

abbrev Full (A : Family (Edge n)) (T : Finset (Fin n)) := pinsAt univ T A

def vel (w : Loads n) (i : Fin n) : Triple (FieldAt n) := fun j => w (i,j)

def rel (v l : Fin n) := pos v - pos l

def rate (v l : Fin n) (u : Loads n) := rel v l ⬝ᵥ vel u l

def along (u : Loads n) (a : Triple (FieldAt n)) : Triple (FieldAt n) := fun i => D u (a i)

def Couples (A : Family (Edge n)) (T : Finset (Fin n)) (k l : Fin n) (s : FieldAt n) :=
  ∀ w ∈ Full A T, vel w k = s • vel w l

def Fiber (A : Family (Edge n)) (T : Finset (Fin n)) (v l : Fin n)
    (ψ : Triple (FieldAt n)) :=
  ∀ w ∈ Full A T, vel w v = rate v l w • ψ

theorem norm_ne {u : Triple (FieldAt n)} (h : u ≠ 0) : u ⬝ᵥ u ≠ 0 := by
  obtain ⟨p,hp⟩ := Placement.exists_real n
  let f : FieldAt n →+* ℝ := IsFractionRing.lift
    (g := (aeval p : Graver.Poly n →ₐ[ℚ] ℝ).toRingHom) hp
  intro hz
  have he : (fun i => f (u i)) ⬝ᵥ (fun i => f (u i)) = 0 := by
    simpa only [dotProduct,map_sum,map_mul,map_zero] using congrArg f hz
  apply h
  funext i
  apply f.injective
  rw [Pi.zero_apply,map_zero]
  exact congrFun (dotProduct_self_eq_zero.mp he) i

theorem pos_ne {v l : Fin n} (h : v ≠ l) (j : Fin 3) : pos v j ≠ pos l j := by
  intro e
  have he := IsFractionRing.injective (Graver.Poly n) (FieldAt n) e
  exact h (congrArg Prod.fst (X_injective he))

theorem component_bracket {u w : Loads n} (h : Couples A T k l s)
    (hu : u ∈ Full A T) (hw : w ∈ Full A T) (j : Fin 3) :
    D u s * w (l,j) = D w s * u (l,j) := by
  have e := congrFun (h _ (bracket_mem hu hw)) j
  have a : w (k,j) = s * w (l,j) := congrFun (h _ hw) j
  have b : u (k,j) = s * u (l,j) := congrFun (h _ hu) j
  simp only [vel,bracket,Pi.smul_apply,smul_eq_mul,a,b,D_mul] at e
  linear_combination e

theorem constant_rate {u : Loads n} (h : Couples A T k l s)
    (hu : u ∈ Full A T) (kl : k ≠ l)
    (onto : ∀ y : Triple (FieldAt n), rel k l ⬝ᵥ y = 0 → ∃ w ∈ Full A T, vel w l = y) :
    D u s = 0 := by
  let x := rel k l
  have nz : x 2 ≠ 0 := sub_ne_zero.mpr (pos_ne kl 2)
  obtain ⟨w,hw,ew⟩ := onto ![x 2,0,-x 0] (by
    change x ⬝ᵥ _ = _
    simp [dotProduct,Fin.sum_univ_three];ring)
  obtain ⟨r,hr,er⟩ := onto ![0,x 2,-x 1] (by
    change x ⬝ᵥ _ = _
    simp [dotProduct,Fin.sum_univ_three];ring)
  have w0 : w (l,0) = x 2 := congrFun ew 0
  have w1 : w (l,1) = 0 := congrFun ew 1
  have r1 : r (l,1) = x 2 := congrFun er 1
  have z := component_bracket h hw hr 1
  rw [w1,r1,mul_zero] at z
  have e := component_bracket h hu hw 0
  rw [w0,(mul_eq_zero.mp z).resolve_right nz,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_right nz

theorem D_dot (u : Loads n) (a b : Triple (FieldAt n)) :
    D u (a ⬝ᵥ b) = a ⬝ᵥ along u b + along u a ⬝ᵥ b := by
  simp [along,dotProduct,map_sum,D_mul,Finset.sum_add_distrib]

theorem D_rel (u : Loads n) (v l : Fin n) :
    along u (rel v l) = vel u v - vel u l := by
  funext i
  simp [along,rel,vel]

theorem D_rate {u w : Loads n} (fix : Fiber A T v l ψ)
    (hu : u ∈ Full A T) (hw : w ∈ Full A T) :
    D u (rate v l w) - D w (rate v l u) - rate v l (bracket u w) =
      rate v l u * (ψ ⬝ᵥ vel w l) - rate v l w * (ψ ⬝ᵥ vel u l) := by
  have eq : vel (bracket u w) l = along u (vel w l) - along w (vel u l) := rfl
  unfold rate
  rw [D_dot,D_dot,D_rel,D_rel,eq,dotProduct_sub,sub_dotProduct,sub_dotProduct,
    fix u hu,fix w hw,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    dotProduct_comm (vel w l) (vel u l)]
  unfold rate
  ring

def defect (ψ : Triple (FieldAt n)) (l : Fin n) (u : Loads n) :=
  along u ψ - (ψ ⬝ᵥ vel u l) • ψ

theorem coupled_defect {u w : Loads n} (fix : Fiber A T v l ψ)
    (hu : u ∈ Full A T) (hw : w ∈ Full A T) :
    rate v l w • defect ψ l u = rate v l u • defect ψ l w := by
  have diff := D_rate fix hu hw
  funext j
  have e := congrFun (fix _ (bracket_mem hu hw)) j
  have a : w (v,j) = rate v l w * ψ j := congrFun (fix _ hw) j
  have b : u (v,j) = rate v l u * ψ j := congrFun (fix _ hu) j
  change D u (w (v,j)) - D w (u (v,j)) = rate v l (bracket u w) * ψ j at e
  rw [a,b,D_mul,D_mul] at e
  simp only [defect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,along]
  linear_combination e - ψ j * diff

theorem pole_identity {u : Loads n} (fix : Fiber (without A k) T v l ψ)
    (couple : Couples A T k l s) (hu : u ∈ Full A T)
    (ds : D u s = 0) (pole : s = ψ ⬝ᵥ rel v k) :
    defect ψ l u ⬝ᵥ rel v k + rate v l u * (ψ ⬝ᵥ ψ) = 0 := by
  have hw : u ∈ Full (without A k) T := pinned_iff.mpr
    ⟨(pinned_iff.mp hu).1,fun e he => (pinned_iff.mp hu).2 e he.1⟩
  rw [pole,D_dot,D_rel,fix _ hw,couple _ hu,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul] at ds
  rw [defect,sub_dotProduct,smul_dotProduct,smul_eq_mul,← pole]
  linear_combination ds

variable {x m b : Fin (n+1)}

theorem old_linear (x : Fin (n+1)) (r : FieldAt n) (g : Triple (FieldAt n))
    (h : renameField x r + (fun i => renameField x (g i)) ⬝ᵥ pos x = 0) :
    g = 0 := by
  letI := (renameField x).toAlgebra
  have eq : C r + ∑ i, C (g i) * X i = (0 : Poly (FieldAt n)) := by
    apply (Generic.independent x).eq_zero_of_aeval_eq_zero
    simp only [map_add,map_sum,map_mul,aeval_C,aeval_X]
    exact h
  funext j
  have c := congrArg (coeff (Finsupp.single j 1)) eq
  have ne : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single j 1 := by simp [eq_comm]
  simpa [coeff_sum,coeff_C,coeff_C_mul,coeff_X',ne,Finsupp.single_left_inj] using c

theorem forced_zero (x b : Fin (n+1)) (bx : b ≠ x) {g : Triple (FieldAt (n+1))}
    (old : ∀ j, ∃ a, renameField x a = g j)
    {r : FieldAt (n+1)} (hr : ∃ a, renameField x a = r)
    (h : g ⬝ᵥ rel b x + r = 0) : r = 0 := by
  choose z hz using old
  choose p hp using retained_pos x b bx
  obtain ⟨c,hc⟩ := hr
  have eq : (fun j => renameField x (z j)) = g := funext hz
  have e : z = 0 := by
    apply old_linear x (-(z ⬝ᵥ p + c))
    rw [eq,map_neg,map_add,hc]
    have a : renameField x (z ⬝ᵥ p) = g ⬝ᵥ pos b := by simp [dotProduct,map_sum,hz,hp]
    rw [a]
    rw [rel,dotProduct_sub] at h
    linear_combination -h
  simp [e] at eq
  rw [show g = 0 from eq.symm,zero_dotProduct,zero_add] at h
  exact h

theorem transverse_rate (xm : m ≠ x) (bm : b ≠ m) (bx : b ≠ x) :
    ∃ y : Triple (FieldAt (n+1)), rel x m ⬝ᵥ y = 0 ∧ rel b m ⬝ᵥ y ≠ 0 := by
  let u := rel x m
  refine ⟨![u 1,-u 0,0],?_,?_⟩
  · change u ⬝ᵥ _ = _
    simp [dotProduct,Fin.sum_univ_three];ring
  · intro zero
    choose p hp using retained_pos x b bx
    choose q hq using retained_pos x m xm
    let g : Triple (FieldAt n) := ![-(p 1-q 1),p 0-q 0,0]
    have eq : g = 0 := by
      apply old_linear x (-(g ⬝ᵥ q))
      simp [g,dotProduct,Fin.sum_univ_three,hp,hq]
      simp [u,rel,dotProduct,Fin.sum_univ_three] at zero
      linear_combination zero
    have he : p 0 - q 0 = 0 := congrFun eq 1
    exact pos_ne bm 0 (by rw [← hp,← hq,sub_eq_zero.mp he])

theorem pole_excluded {A : Family (Edge (n+1))} {T : Finset (Fin (n+1))}
    {s : FieldAt (n+1)} {ψ : Triple (FieldAt (n+1))}
    (xm : m ≠ x) (bm : b ≠ m) (bx : b ≠ x)
    (ns : s ≠ 0) (fix : Fiber (without A x) T b m ψ)
    (couple : Couples A T x m s)
    (onto : ∀ y : Triple (FieldAt (n+1)), rel x m ⬝ᵥ y = 0 →
      ∃ w ∈ Full A T, vel w m = y)
    (old : ∀ j, ∃ a, renameField x a = ψ j)
    {w : Loads (n+1)} (hw : w ∈ Full (without A x) T)
    (ow : ∀ i, i ≠ x → ∀ j, ∃ a, renameField x a = w (i,j))
    (nw : rate b m w ≠ 0) : s ≠ ψ ⬝ᵥ rel b x := by
  intro pole
  obtain ⟨y,hy,ny⟩ := transverse_rate xm bm bx
  obtain ⟨u,hu,huy⟩ := onto y hy
  have hu' : u ∈ Full (without A x) T := pinned_iff.mpr
    ⟨(pinned_iff.mp hu).1,fun e he => (pinned_iff.mp hu).2 e he.1⟩
  have nu : rate b m u ≠ 0 := by rw [rate,huy]; exact ny
  have zero := pole_identity fix couple hu (constant_rate couple hu xm.symm onto) pole
  have eq : defect ψ m w ⬝ᵥ rel b x + rate b m w * (ψ ⬝ᵥ ψ) = 0 := by
    apply mul_left_cancel₀ nu
    rw [mul_add,← smul_eq_mul,← smul_dotProduct,coupled_defect fix hw hu',
      smul_dotProduct,smul_eq_mul]
    linear_combination rate b m w * zero
  choose z hz using old
  choose r hr using ow m xm
  choose g hg using fun j => D_old x w ow (z j)
  choose p hp using retained_pos x b bx
  choose q hq using retained_pos x m xm
  have v : ∀ j, ∃ a, renameField x a = defect ψ m w j := by
    intro j
    refine ⟨g j - (z ⬝ᵥ r) * z j,?_⟩
    simp [defect,along,vel,dotProduct,map_sum,hg,hz,hr]
  have e : ∃ a, renameField x a = rate b m w * (ψ ⬝ᵥ ψ) := by
    refine ⟨((p-q) ⬝ᵥ r) * (z ⬝ᵥ z),?_⟩
    simp [rate,rel,vel,dotProduct,map_sum,hp,hq,hr,hz]
  have bad := forced_zero x b bx v e eq
  have nz : ψ ≠ 0 := by intro hz;exact ns (by rw [pole,hz,zero_dotProduct])
  exact mul_ne_zero nw (norm_ne nz) bad

end Graver.Mover

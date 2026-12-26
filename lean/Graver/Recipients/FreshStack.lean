import Graver.Recipients.Triple

/-! Homogeneous extension of the three-row minors from the omitted
vertex to every vector. The total degree is at most four. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

open Stack MvPolynomial

theorem quartic [CharZero K] (a b c d e f g : Dual K W) (u v w : W)
    (zero : ∀ t : K, t ≠ 0 → det (a+t • b) (c+t • d) (e+t • f+t^2 • g) u v w = 0) :
    det a c e u v w = 0 := by
  let h (i j : W) := a i * d j + b i * c j - (a j * d i + b j * c i)
  have p (i j : W) (t : K) : Minor (a+t • b) (c+t • d) i j =
      Minor a c i j + t * h i j + t^2 * Minor b d i j := by
    simp [Minor,h]; ring
  have eval (t : K) (nt : t ≠ 0) := zero t nt
  simp only [det,p,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at eval
  unfold det
  linear_combination 5*eval 1 one_ne_zero - 10*eval 2 (by norm_num) +
    10*eval 3 (by norm_num) - 5*eval 4 (by norm_num) + eval 5 (by norm_num)

theorem lift_any [CharZero K] (E : Basis J K Z)
    (A B : Row K Z W) (C : Z → Dual K W) (u v w : W)
    (finite : ∀ x : Fin 3 → K, det (A (lift E (bary x))) (B (lift E (bary x)))
      (C (lift E (bary x))) u v w = 0)
    (scale : ∀ t : K, ∀ y, ∃ s : K, C (t • y) = s • C y)
    (vary : ∀ y z, ∃ f g : Dual K W, ∀ t : K, C (y+t • z) = C y + t • f + t^2 • g)
    (z : Z) : det (A z) (B z) (C z) u v w = 0 := by
  let f : Z →ₗ[K] K := ∑ i, E.coord i
  have act (y : Z) : f y = ∑ i, E.repr y i := by
    simp [f,LinearMap.sum_apply,Basis.coord_apply]
  have reg (y : Z) (nz : f y ≠ 0) : det (A y) (B y) (C y) u v w = 0 := by
    let t (i : J) := E.repr y i / f y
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
    have eq : f y • lift E (bary x) = y := by
      rw [hx,lift,Finset.smul_sum]
      simp only [smul_smul,t,mul_div_cancel₀ _ nz,E.sum_repr]
    obtain ⟨s,hs⟩ := scale (f y) (lift E (bary x))
    rw [← eq,map_smul,map_smul,hs,det_smul,det_cycle,det_smul,det_cycle,det_smul,det_cycle,
      finite,mul_zero,mul_zero,mul_zero]
  by_cases hz : f z = 0
  · obtain ⟨q,r,h⟩ := vary z (E 0)
    apply quartic _ (A (E 0)) _ (B (E 0)) _ q r
    intro t nt
    rw [← map_smul A,← map_add,← map_smul B,← map_add,← h]
    have hv : f (E 0) = 1 := by simp [act,Finsupp.single_apply]
    exact reg _ (by simp [hz,hv,nt])
  exact reg z hz

variable {S : Type} [Field S] [Algebra S K]
def Polys (S : Type) [Field S] [Algebra S K] (E : Basis J K Z) (U : Basis I K W)
    (D : Z → Dual K W) : Prop :=
  ∀ m : I, ∃ p : MvPolynomial (Fin 3) S, ∀ x : Fin 3 → K,
    aeval x p = D (lift E (bary x)) (U m)

theorem linear_polys (D : Row K Z W)
    (E : Basis J K Z) (U : Basis I K W) (old : OldD (algebraMap S K) D E U) :
    Polys S E U D := by
  intro m
  obtain ⟨t,ht⟩ := old m
  let y : J → MvPolynomial (Fin 3) S := bary X
  refine ⟨∑ i, y i * C (t i), fun x => ?_⟩
  have hy (i : J) : aeval x (y i) = bary x i := by
    cases i using Fin.cases <;> simp [y,bary]
  simp only [map_sum,map_mul,hy,aeval_C,ht,lift,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem quadratic_polys (B : Quad K Z W)
    (E : Basis J K Z) (U : Basis I K W) (old : OldQ (algebraMap S K) B E U) :
    Polys S E U (fun z => B z z) := by
  intro m
  obtain ⟨t,ht⟩ := old m
  let y : J → MvPolynomial (Fin 3) S := bary X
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

theorem det_polys (A B C : Z → Dual K W) (E : Basis J K Z) (U : Basis I K W)
    (p : Polys S E U A) (q : Polys S E U B) (r : Polys S E U C)
    (x : Fin 3 → K) (fresh : AlgebraicIndependent S x)
    (zero : ∀ u v w, det (A (lift E (bary x))) (B (lift E (bary x)))
      (C (lift E (bary x))) u v w = 0) (y : Fin 3 → K) :
    ∀ u v w, det (A (lift E (bary y))) (B (lift E (bary y))) (C (lift E (bary y))) u v w = 0 := by
  apply det_basis U
  choose a ha using p
  choose b hb using q
  choose c hc using r
  intro i j k
  let m := fun i j => a i * b j - a j * b i
  let f := m i j * c k - m k j * c i - m i k * c j
  have act (z : Fin 3 → K) : aeval z f = det (A (lift E (bary z))) (B (lift E (bary z)))
      (C (lift E (bary z))) (U i) (U j) (U k) := by
    simp only [f,m,det,Minor,map_mul,map_sub,ha,hb,hc]
  rw [← act,fresh.eq_zero_of_aeval_eq_zero f (by rw [act,zero]),map_zero]

theorem small_at [CharZero K] [FiniteDimensional K W]
    {L : Type} (M : L → Row K Z W) (Q : Quad K Z W) (E : Basis J K Z) (U : Basis I K W)
    (om : ∀ i, OldD (algebraMap S K) (M i) E U) (oq : OldQ (algebraMap S K) Q E U)
    (x : Fin 3 → K) (fresh : AlgebraicIndependent S x) (dim : finrank K W = 4)
    (T : Submodule K W) (two : finrank K T = 2)
    (van : ∀ i w, w ∈ T → M i (lift E (bary x)) w = 0)
    (diag : ∀ w ∈ T, Q (lift E (bary x)) (lift E (bary x)) w = 0) :
    Small (span K (Set.range M)) Q := by
  have p (i) := linear_polys (M i) E U (om i)
  apply small_of_minors
  · intro i j k z u v w
    exact lift_any E (M i) (M j) (M k) u v w
      (fun y => det_polys _ _ _ E U (p i) (p j) (p k) x fresh
        (det_zero dim T two (van i) (van j) (van k)) y u v w)
      (fun t y => ⟨t,map_smul _ _ _⟩)
      (fun y r => ⟨M k r,0,fun t => by simp⟩) z
  intro i j z u v w
  apply lift_any E (M i) (M j) (fun y => Q y y) u v w
  · exact fun y => det_polys _ _ _ E U (p i) (p j) (quadratic_polys Q E U oq) x fresh
      (det_zero dim T two (van i) (van j) diag) y u v w
  · exact fun t y => ⟨t^2,by simp [pow_two,smul_smul]⟩
  intro y r
  refine ⟨Q y r + Q r y,Q r r,fun t => ?_⟩
  ext k
  simp
  ring

theorem minor_basis (a b : Dual K W) (U : Basis I K W)
    (h : ∀ i j, Minor a b (U i) (U j) = 0) : ∀ u v, Minor a b u v = 0 := by
  have aux (u : W) (zero : ∀ i, Minor a b u (U i) = 0) (v : W) : Minor a b u v = 0 := by
    have eq : a u • b = b u • a := by
      apply U.ext
      intro i
      simp only [LinearMap.smul_apply,smul_eq_mul,mul_comm (b u)]
      exact sub_eq_zero.mp (zero i)
    exact sub_eq_zero.mpr (by simpa [mul_comm (b u)] using DFunLike.congr_fun eq v)
  intro u v
  apply aux
  intro i
  unfold Minor
  rw [sub_eq_zero,eq_comm]
  exact sub_eq_zero.mp (aux _ (h i) u)

theorem minor_any [CharZero K] (A B : Row K Z W) (E : Basis J K Z)
    (u v : W) (zero : ∀ y : Fin 3 → K, Minor (A (lift E (bary y))) (B (lift E (bary y))) u v = 0)
    (z : Z) : Minor (A z) (B z) u v = 0 := by
  let f := LinearMap.fst K W K
  let g := LinearMap.snd K W K
  let L := (f.dualMap.comp A)
  let R := (f.dualMap.comp B)
  have eq (y) : det (L y) (R y) g (u,0) (v,0) (0,1) = Minor (A y) (B y) u v := by
    simp [det,Minor,L,R,f,g]
  rw [← eq]
  apply lift_any E L R (fun _ => g)
  · intro y
    rw [eq,zero]
  · exact fun t y => ⟨1,by simp⟩
  exact fun y z => ⟨0,0,by simp⟩

theorem rank_at [CharZero K] {L : Type} (M : L → W →ₗ[K] Dual K Z)
    (E : Basis J K Z) (U : Basis I K W)
    (om : ∀ i, OldD (algebraMap S K) (M i).flip E U)
    (x : Fin 3 → K) (fresh : AlgebraicIndependent S x) (many : ¬ RankOne M) :
    ∃ i j u v, Frame ((M i).flip (lift E (bary x))) ((M j).flip (lift E (bary x))) u v := by
  by_contra! none
  apply many
  intro i j u v z
  have atx (p q : W) :
      Minor ((M i).flip (lift E (bary x))) ((M j).flip (lift E (bary x))) p q = 0 := by
    by_contra nz
    obtain ⟨r,s,h⟩ := normalize' nz
    exact none i j r s h
  choose a ha using linear_polys _ _ _ (om i)
  choose b hb using linear_polys _ _ _ (om j)
  apply sub_eq_zero.mp
  apply minor_basis ((M i).flip z) ((M j).flip z) U
  intro k l
  let p := a k * b l - a l * b k
  have act (t : Fin 3 → K) : aeval t p =
      Minor ((M i).flip (lift E (bary t))) ((M j).flip (lift E (bary t))) (U k) (U l) := by
    simp only [p,map_sub,map_mul,ha,hb,Minor]
  apply minor_any _ _ E
  intro y
  rw [← act,fresh.eq_zero_of_aeval_eq_zero p (by rw [act,atx]),map_zero]

end Plane
end Graver.Recipients

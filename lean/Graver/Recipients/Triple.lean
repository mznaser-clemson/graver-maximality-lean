import Graver.Recipients.Complement

/-! Three by three minors, and passage to constant row combinations. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

def det (a b c : Dual K W) (u v w : W) :=
  Minor a b u v * c w - Minor a b w v * c u - Minor a b u w * c v

theorem det_cycle (a b c : Dual K W) (u v w : W) :
    det a b c u v w = det c a b u v w := by unfold det Minor; ring

theorem det_flip (a b c : Dual K W) (u v w : W) :
    det a b c u v w = det b c a v w u := by unfold det Minor; ring

theorem det_swap (a b c : Dual K W) (u v w : W) :
    det a b c u v w = -det a c b u v w := by unfold det Minor; ring

theorem det_add (a b c d : Dual K W) (u v w : W) :
    det a b (c+d) u v w = det a b c u v w + det a b d u v w := by
  simp [det,Minor]; ring

theorem det_smul (a b c : Dual K W) (u v w : W) (t : K) :
    det a b (t • c) u v w = t * det a b c u v w := by
  simp [det,Minor]; ring

theorem from_minors {a b c : Dual K W} {u v : W}
    (p : Frame a b u v) (zero : ∀ w, det a b c u v w = 0) : Planar a b c := by
  refine ⟨c u,c v,?_⟩
  ext w
  have := zero w
  simp [det,Minor,p.au,p.av,p.bu,p.bv] at this
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination this

def Small (R : Submodule K (Row K Z W)) (Q : Quad K Z W) : Prop :=
  ∀ A ∈ R, ∀ B ∈ R, ∀ z u v w, det (A z) (B z) (Q z z) u v w = 0 ∧
    ∀ C ∈ R, det (A z) (B z) (C z) u v w = 0

variable {R : Submodule K (Row K Z W)} {Q : Quad K Z W} {A B C : Row K Z W}

theorem Small.ordinary (low : Small R Q) (ha : A ∈ R) (hb : B ∈ R) (hc : C ∈ R) :
    Dependent A B C := fun z u v f => from_minors f fun w => (low A ha B hb z u v w).2 C hc

theorem Small.extra (low : Small R Q) (ha : A ∈ R) (hb : B ∈ R) :
    Dependent A B (fun z => Q z z) := fun z u v f =>
  from_minors f fun w => (low A ha B hb z u v w).1

theorem det_span {M : I → Row K Z W} {z : Z} {a b : Dual K W} {u v w : W}
    (zero : ∀ i, det a b (M i z) u v w = 0)
    (C : Row K Z W) (hc : C ∈ span K (Set.range M)) : det a b (C z) u v w = 0 := by
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact zero _
  | zero => simp [det]
  | add x y _ _ hx hy => rw [LinearMap.add_apply,det_add,hx,hy,add_zero]
  | smul t x _ hx => rw [LinearMap.smul_apply,det_smul,hx,mul_zero]

theorem small_of_minors {M : I → Row K Z W}
    (linear : ∀ i j k z u v w, det (M i z) (M j z) (M k z) u v w = 0)
    (quad : ∀ i j z u v w, det (M i z) (M j z) (Q z z) u v w = 0) :
    Small (span K (Set.range M)) Q := by
  intro A ha B hb z u v w
  have general (c : Dual K W) (h : ∀ i j, det (M i z) (M j z) c u v w = 0) :
      det (A z) (B z) c u v w = 0 := by
    rw [det_cycle]
    apply det_span _ B hb
    intro j
    rw [det_cycle]
    apply det_span _ A ha
    intro i
    rw [det_cycle]
    exact h _ _
  refine ⟨general _ (fun i j => quad i j z u v w),?_⟩
  exact fun C hc => general _ (fun i j => det_span (fun k => linear i j k z u v w) C hc)

theorem det_zero [FiniteDimensional K W] (dim : finrank K W = 4)
    (E : Submodule K W) (two : finrank K E = 2)
    {a b c : Dual K W} (ha : ∀ w ∈ E, a w = 0) (hb : ∀ w ∈ E, b w = 0)
    (hc : ∀ w ∈ E, c w = 0) (u v w : W) : det a b c u v w = 0 := by
  by_contra bad
  let z : Fin 3 → Dual K W := ![a,b,c]
  have mem (i) : z i ∈ E.dualAnnihilator := by
    apply (mem_dualAnnihilator _).mpr
    fin_cases i
    · exact ha
    · exact hb
    exact hc
  have li : LinearIndependent K z := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    simp only [Fin.sum_univ_three,z,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two] at hx
    have last (a b c : Dual K W) (r s t : K) (h : r • a + s • b + t • c = 0)
        (ne : det a b c u v w ≠ 0) : t = 0 := by
      apply (mul_eq_zero.mp (show t * det a b c u v w = 0 from ?_)).resolve_right ne
      rw [← det_smul,eq_neg_of_add_eq_zero_right h]
      simp [det,Minor]
      ring
    fin_cases i
    · apply last b c a (x 1) (x 2) _ _ _
      · rw [add_comm,← add_assoc]
        exact hx
      · rwa [det_cycle]
    · apply last c a b (x 2) (x 0) _ _ _
      · rw [add_assoc,add_comm]
        exact hx
      · rwa [det_cycle,det_cycle]
    · exact last _ _ _ _ _ _ hx bad
  have sub : span K (Set.range z) ≤ E.dualAnnihilator :=
    span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i)
  have cnt := Submodule.finrank_mono sub
  rw [finrank_span_eq_card li,Fintype.card_fin] at cnt
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq E
  omega

theorem det_basis {a b c : Dual K W} (E : Basis I K W)
    (test : ∀ i j k, det a b c (E i) (E j) (E k) = 0) :
    ∀ u v w, det a b c u v w = 0 := by
  have last (x y z : Dual K W) (u v : W)
      (h : ∀ k, det x y z u v (E k) = 0) (w : W) : det x y z u v w = 0 := by
    let L : Dual K W :=
      Minor x y u v • z - z u • (y v • x - x v • y) - z v • (x u • y - y u • x)
    have eq (t) : det x y z u v t = L t := by simp [L,det,Minor]; ring
    have zero : L = 0 := E.ext fun k => (eq _).symm.trans (h k)
    rw [eq,zero,LinearMap.zero_apply]
  intro u v w
  apply last
  intro k
  rw [det_flip,det_flip]
  apply last
  intro j
  rw [det_flip,det_flip]
  apply last
  intro i
  rw [det_flip,det_flip]
  exact test _ _ _

end Plane
end Graver.Recipients

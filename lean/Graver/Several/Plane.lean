import Graver.Mover.Graph
import Graver.Several.Bracket
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Mover Twin
open scoped Classical
variable {n : ℕ} {A : Family (Edge n)} {U T : Finset (Fin n)}

def vector {K : Type} [Field K] (e : Fin 3 → K) (x : Fin 2 → K) : Fin 3 → K :=
  ![-(e 1 * x 0 + e 2 * x 1) / e 0,x 0,x 1]

theorem ortho {K : Type} [Field K] (e : Fin 3 → K) (ne : e 0 ≠ 0) (x : Fin 2 → K) :
    (∑ j, e j * vector e x j) = 0 := by
  simp [Fin.sum_univ_three,vector]
  field_simp

theorem comp_func (z : Loads n) (i : Fin n) (j : Fin 3) :
    component (functional n z) i j = z (i,j) := by
  change Pi.single (i,j) 1 ⬝ᵥ z = _
  simp

def coors (V : Submodule (FieldAt n) (Loads n)) (i : Fin n) :
    V →ₗ[FieldAt n] (Fin 2 → FieldAt n) :=
  LinearMap.pi fun j => (LinearMap.proj (i,j.succ)).comp V.subtype

theorem vector_tail {K : Type} [Field K] (e : Fin 3 → K) (x : Fin 2 → K) (j : Fin 2) :
    vector e x j.succ = x j := by fin_cases j <;> rfl

theorem field_closed {u w : pinsAt U T A} {D E : Flow n}
    (du : tracks D (functional n u.val)) (ew : tracks E (functional n w.val)) :
    ∃ b : pinsAt U T A, functional n b.val =
      bracket D E (functional n u.val) (functional n w.val) := by
  let v := bracket D E (functional n u.val) (functional n w.val)
  have hu : functional n u.val ∈ velocities A := (vel_iff _ _).mpr (pinned_iff.mp u.property).2
  have hw : functional n w.val ∈ velocities A := (vel_iff _ _).mpr (pinned_iff.mp w.property).2
  have m : (functional n).symm v ∈ pinsAt U T A := by
    apply pinned_iff.mpr
    refine ⟨fun i hi j => ?_,fun e he => ?_⟩
    · rw [← comp_func ((functional n).symm v) i j,LinearEquiv.apply_symm_apply]
      unfold v
      rw [bracket_apply,comp_func,comp_func,(pinned_iff.mp w.property).1 i hi,
        (pinned_iff.mp u.property).1 i hi,map_zero,map_zero,sub_zero]
    change functional n ((functional n).symm v) (loadRow e) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact (vel_iff _ _).mp (closed du ew hu hw) e he
  exact ⟨⟨_,m⟩, (functional n).apply_symm_apply _⟩

set_option maxHeartbeats 900000 in
theorem no_product (k l : Fin n) (ne : k ≠ l)
    (dim : finrank (FieldAt n) (pinsAt U T A) = 4)
    (fill : ∀ x y : Fin 2 → FieldAt n, ∃ w : pinsAt U T A,
      (∀ j, w.val (k,j) = vector (pos k - pos l) x j) ∧
      ∀ j, w.val (l,j) = vector (pos k - pos l) y j) : False := by
  let V := pinsAt U T A
  let P := (coors V k).prod (coors V l)
  let e := pos k - pos l
  have nz (j : Fin 3) : e j ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    have h : (k,j) = (l,j) := (placement_generic n).injective eq
    exact ne (congrArg Prod.fst h)
  have coordinates (x y : Fin 2 → FieldAt n) :
      ∃ w : V, P w = (x,y) ∧ (∀ j, w.val (k,j) = vector e x j) ∧
        ∀ j, w.val (l,j) = vector e y j := by
    obtain ⟨w,hk,hl⟩ := fill x y
    refine ⟨w,Prod.ext (funext fun j => ?_) (funext fun j => ?_),hk,hl⟩
    · exact (hk j.succ).trans (vector_tail _ _ _)
    exact (hl j.succ).trans (vector_tail _ _ _)
  have inj : Function.Injective P := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod,finrank_pi,Fintype.card_fin]; exact dim : finrank (FieldAt n) V =
        finrank (FieldAt n) ((Fin 2 → FieldAt n) × (Fin 2 → FieldAt n)))).mpr
    rintro ⟨x,y⟩
    obtain ⟨w,eq,_⟩ := coordinates x y
    exact ⟨w,eq⟩
  have kill (u : V) : turn k l (functional n u.val) = 0 := by
    obtain ⟨w,eq,hk,_⟩ := coordinates (P u).1 (P u).2
    have same : w = u := inj eq
    subst w
    simp only [turn,comp_func,hk]
    exact ortho _ (nz 0) _
  obtain ⟨u,hk,hl⟩ := fill ![1,0] 0
  obtain ⟨w,gk,gl⟩ := fill 0 ![0,1]
  obtain ⟨D,du⟩ := lift_flow (functional n u.val)
  obtain ⟨E,ew⟩ := lift_flow (functional n w.val)
  obtain ⟨b,hb⟩ := field_closed (u:=u) (w:=w) du ew
  have bad := curl du ew k l
  rw [kill w,kill u,← hb,kill b] at bad
  simp only [comp_func,hk,hl,gk,gl] at bad
  have h1 := nz 1
  have h2 := nz 2
  have h0 := nz 0
  simp only [e,Pi.sub_apply] at h0 h1 h2
  simp [Fin.sum_univ_three,vector,h0,h1,h2,eq_comm] at bad
  rcases bad with bad|bad
  · exact h1 (sub_eq_zero.mpr (sub_eq_zero.mp bad).symm)
  exact h2 (sub_eq_zero.mpr (sub_eq_zero.mp bad).symm)

end Graver.Several

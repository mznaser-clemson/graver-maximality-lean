import Graver.Several.Compression
import Graver.Several.Plane

noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Mover Twin Isolated
open scoped Classical
variable {n : ℕ} {A : Family (Edge (n+1))} {U T : Finset (Fin (n+1))}
  {b k l : Fin (n+1)} {s : FieldAt (n+1)}
set_option maxHeartbeats 900000

theorem vector_linear {K : Type} [Field K] (e : Fin 3 → K) (x : Fin 2 → K) (j : Fin 3) :
    x 0 * vector e ![1,0] j + x 1 * vector e ![0,1] j = vector e x j := by
  fin_cases j <;> simp [vector,div_eq_mul_inv]
  ring

theorem ratio (off : incl A (oldPairs b)) (kb : k ≠ b) (lb : l ≠ b) (ne : k ≠ l)
    (dim : finrank (FieldAt (n+1)) (pinsAt U T A) = 4)
    (plane : ∀ y : Fin 3 → FieldAt (n+1), (∑ j, (pos k j - pos l j)*y j) = 0 →
      ∃ w : pinsAt U T A, (∀ j, w.val (k,j) = s * y j) ∧ ∀ j, w.val (l,j) = y j) :
    s ∈ Set.range (renameField b) := by
  by_contra h
  let V := pinsAt U T A
  let e := pos k - pos l
  have nz : e 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    have h : (k,(0 : Fin 3)) = (l,0) := (placement_generic _).injective eq
    exact ne (congrArg Prod.fst h)
  have get (x : Fin 2 → FieldAt n) :
      (∃ u : V, (∀ j, u.val (k,j) = vector e (renameField b ∘ x) j) ∧ ∀ j, u.val (l,j) = 0) ∧
      ∃ u : V, (∀ j, u.val (k,j) = 0) ∧ ∀ j, u.val (l,j) = vector e (renameField b ∘ x) j := by
    let y := vector e (renameField b ∘ x)
    obtain ⟨w,wk,wl⟩ := plane y (ortho e nz _)
    refine Several.split off h y ?_ w wk wl
    choose r hr using retained_pos b k kb
    choose t ht using retained_pos b l lb
    intro j
    refine ⟨vector (r - t) x j,?_⟩
    fin_cases j <;> simp [y,e,vector,hr,ht,map_div₀]
  have pair (x : Fin 2 → FieldAt (n+1)) (hx : ∃ a, renameField b ∘ a = x) :
      (∃ u : V, (∀ j, u.val (k,j) = vector e x j) ∧ ∀ j, u.val (l,j) = 0) ∧
      ∃ u : V, (∀ j, u.val (k,j) = 0) ∧ ∀ j, u.val (l,j) = vector e x j := by
    obtain ⟨a,rfl⟩ := hx
    exact get a
  obtain ⟨⟨p,pk,pl⟩,q,qk,ql⟩ := pair ![1,0] ⟨![1,0], by funext i; fin_cases i <;> simp⟩
  obtain ⟨⟨r,rk,rl⟩,t,tk,tl⟩ := pair ![0,1] ⟨![0,1], by funext i; fin_cases i <;> simp⟩
  apply no_product k l ne dim
  intro x y
  refine ⟨(x 0 • p + x 1 • r) + (y 0 • q + y 1 • t),fun j => ?_,fun j => ?_⟩
  · simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,pk,qk,rk,tk,mul_zero,add_zero]
    exact vector_linear e x j
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,pl,ql,rl,tl,mul_zero,zero_add]
  exact vector_linear e y j

end Graver.Several

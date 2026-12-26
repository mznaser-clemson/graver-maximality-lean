import Graver.Bridge.PinRank
import Graver.Divisor.Selection

noncomputable section
namespace Graver.Placement
open Spokes One Zero Module Submodule Finset Complete Matrix Divisor
open scoped Classical
variable {n : ℕ} {U X : Finset (Fin n)} {A : Family (Edge n)} {p : Slot n → ℝ}

def pairing (n : ℕ) : (Slot n → ℝ) ≃ₗ[ℝ] Dual ℝ (Slot n → ℝ) where
  toFun w := { toFun := fun y => y ⬝ᵥ w
               map_add' := fun _ _ => add_dotProduct _ _ _
               map_smul' := by intro a y; simp [smul_dotProduct] }
  map_add' := by intro a b; apply LinearMap.ext; intro y; simp [dotProduct_add]
  map_smul' := by intro a b; apply LinearMap.ext; intro y; simp [dotProduct_smul]
  invFun f := fun j => f (Pi.single j 1)
  left_inv := by intro w; funext j; simp
  right_inv := by
    intro f
    apply LinearMap.ext
    intro w
    have h : (∑ s : Slot n, w s • (Pi.single s 1 : Slot n → ℝ)) = w := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply]
    have eq := congrArg f h
    rw [map_sum] at eq
    simp only [map_smul,smul_eq_mul] at eq
    exact eq

abbrev AllRows (U X : Finset (Fin n)) (A : Family (Edge n)) :=
  {e // systemRows U X A e}

def equations (U X : Finset (Fin n)) (A : Family (Edge n)) :
    AllRows U X A → Equation (Slot n)
  | ⟨.inl j,_⟩ => .coordinate j
  | ⟨.inr e,_⟩ => .distance (fun k => (e.val.1,k)) (fun k => (e.val.2,k))

theorem distance_value (p w : Slot n → ℝ) (e : Edge n) :
    (Equation.distance (fun k => (e.val.1,k)) (fun k => (e.val.2,k))).linear p w =
      2 * (testRow false p e ⬝ᵥ w) := by
  have ne := e.property.ne
  have rep : testRow false p e =
      (fun j : Slot n => if j.1 = e.val.1 then p (e.val.1,j.2) - p (e.val.2,j.2) else 0) -
      (fun j : Slot n => if j.1 = e.val.2 then p (e.val.1,j.2) - p (e.val.2,j.2) else 0) := by
    funext j
    simp only [testRow,direct,spoke,direction,Pi.sub_apply]
    split_ifs <;> first | contradiction | omega | ring
  rw [rep,sub_dotProduct]
  simp [Equation.linear,Equation.proj,ContinuousLinearMap.sum_apply,dotProduct,
    Fintype.sum_prod_type,ite_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring


theorem equation_iff (p w : Slot n → ℝ) (i : AllRows U X A) :
    (equations U X A i).linear p w = 0 ↔ pairing n w (pinnedRow p i.val) = 0 := by
  rcases i with ⟨j|e,h⟩
  · change w j = 0 ↔ Pi.single j 1 ⬝ᵥ w = 0
    simp
  · simp only [equations,distance_value,mul_eq_zero,OfNat.ofNat_ne_zero,false_or]
    rfl

theorem kernel_eq (U X : Finset (Fin n)) (A : Family (Edge n)) (p : Slot n → ℝ) :
    pinnedKernel (equations U X A) p =
      (pins ℝ U X ⊔ dist p A).dualAnnihilator.comap (pairing n).toLinearMap := by
  rw [← row_span]
  ext w
  rw [mem_pinnedKernel,mem_comap,mem_dualAnnihilator]
  constructor
  · intro hw
    have h : rows ℝ (pinnedRow p) (systemRows U X A) ≤ LinearMap.ker (pairing n w) := by
      apply span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      exact (equation_iff p w ⟨e,he⟩).mp (hw _)
    exact fun _ hy => h hy
  · intro h e
    exact (equation_iff p w e).mpr (h _ (subset_span ⟨e.val,e.property,rfl⟩))

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem kernel_dim (gen : AlgebraicIndependent ℚ p) (sub : X ⊆ U)
    (big : 3 ≤ X.card) (clique : incl (onSet X) A) (edges : incl A (onSet U)) :
    finrank ℝ (pinnedKernel (equations U X A) p) =
      finrank (FieldAt n) (Motions A (onSet U)) := by
  have eq := ((pairing n).submoduleMap (pinnedKernel (equations U X A) p)).finrank_eq
  rw [kernel_eq,map_comap_eq_of_surjective (show Function.Surjective
    (pairing n).toLinearMap from (pairing n).surjective)] at eq
  rw [kernel_eq,eq]
  have a := pinned_dim gen sub big clique edges
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (pins ℝ U X ⊔ dist p A)
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at b
  omega

end Graver.Placement

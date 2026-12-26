import Graver.Comparison.X
import Graver.FlatProof.Coloop

/-! One-line specialization. The missing endpoint can supply the three
indeterminates for the apex, so the remaining five-point circuit survives. -/
noncomputable section
namespace Graver.CofactorFan
open Spokes Complete Finset Comparison Midpoint Zero One MvPolynomial
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 700000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j : Fin n}

theorem midpoint_rank (A : Family (Graver.Edge n)) (off : ∀ e, A e → ¬ touches e j)
    (ij : i ≠ j) :
    cofactor n A ≤ rowRank (FieldAt n) (testRow true (position v i j)) A := by
  let ψ := algebraMap (Poly n) (FieldAt n)
  let m : Slot n → Poly n := fun s =>
    if s.1 = v then (X (i,s.2) + X (j,s.2)) * C (2 : ℚ)⁻¹ else X s
  let p : Slot n → FieldAt n := fun s =>
    if s.1 = j then 2 * pos v s.2 - pos i s.2 else pos s.1 s.2
  let φ := eval₂Hom (algebraMap ℚ (FieldAt n)) p
  have h := generic_bound (testRow true m) φ ψ (IsFractionRing.injective _ _) A
  have half (f : Poly n →+* FieldAt n) : f (C (2 : ℚ)⁻¹) = (2 : FieldAt n)⁻¹ := by
    change (f.comp C) (2 : ℚ)⁻¹ = (2 : FieldAt n)⁻¹
    rw [map_inv₀,map_ofNat]
  have idp : ψ ∘ m = position v i j := by
    funext s
    simp only [Function.comp_apply,m,position,Midpoint.center]
    split
    · rw [map_mul,map_add,half,div_eq_mul_inv]
      rfl
    · rfl
  have hx (s : Slot n) (ne : s.1 ≠ j) : (φ ∘ m) s = pos s.1 s.2 := by
    have ev (t : Slot n) : φ (X t) = p t := eval₂Hom_X' _ _ _
    simp only [Function.comp_apply,m]
    split
    · rename_i eq
      rw [map_mul,map_add,half,ev,ev]
      simp only [p,if_neg ij,if_pos rfl,eq]
      ring
    · rw [ev,show p s = _ from if_neg ne]
  simp only [eval_row,idp] at h
  have eq : rows (FieldAt n) (testRow true (φ ∘ m)) A = rows (FieldAt n) (row true) A := by
    unfold rows
    apply congrArg (Submodule.span (FieldAt n))
    apply Set.image_congr
    intro e he
    have left : e.val.1 ≠ j := fun h => off e he (.inl h)
    have right : e.val.2 ≠ j := fun h => off e he (.inr h)
    change direct e.val.1 e.val.2 (spoke true _ _ _) =
      direct e.val.1 e.val.2 (Zero.direction true (diff e))
    unfold spoke
    simp only [fun t => hx (e.val.1,t) left,fun t => hx (e.val.2,t) right]
    rfl
  change Module.finrank (FieldAt n) (rows _ (testRow true (φ ∘ m)) A) ≤ _ at h
  rw [eq] at h
  exact h

theorem midpoint_circuit {b : Finset (Fin n)} (big : 5 ≤ b.card) (off : j ∉ b)
    (ij : i ≠ j) {e : Graver.Edge n} (he : onSet b e) :
    testRow true (position v i j) e ∈ rows (FieldAt n) (testRow true (position v i j))
      (Spokes.erase (onSet b) e) := by
  let r := rowRank (FieldAt n) (testRow true (position v i j))
  let A := Spokes.erase (onSet b) e
  have same : (cofactor n).spans A e := FlatProof.big_edge big (fun _ h => h) he
  have lower : cofactor n A ≤ r A :=
    midpoint_rank A (fun _ m t => off (inside m.1 t)) ij
  apply (Isolated.spans_iff _ _ _).mp
  apply le_antisymm _ (r.self_le _ _)
  have up : r (add A e) ≤ cofactor n (add A e) := specialize true _ _
  exact up.trans (same.le.trans lower)

end Graver.CofactorFan

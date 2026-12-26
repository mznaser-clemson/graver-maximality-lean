import Graver.Bridge.Real
import Graver.Equality

/-! # Rank equality at separate real placements in dimensions three and two

Only the two planar coordinates per vertex are assumed algebraically independent
in the cofactor matrix. The spatial and planar placements need not be jointly
independent. -/

noncomputable section
namespace Graver.Planar
open Spokes MvPolynomial

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- The cofactor row at a planar placement, with three columns per vertex. -/
def row (p : Fin n × Fin 2 → R) (e : Edge n) : Slot n → R :=
  let x := p (e.val.1,0) - p (e.val.2,0)
  let y := p (e.val.1,1) - p (e.val.2,1)
  One.direct e.val.1 e.val.2 (fun i => if i = 0 then x ^ 2 else if i = 1 then x * y else y ^ 2)

theorem map_row (f : R →+* S) (p : Fin n × Fin 2 → R) (e : Edge n) (s : Slot n) :
    f (row p e s) = row (f ∘ p) e s := by
  simp only [row,One.direct,Function.comp_apply]
  split_ifs <;> simp

def includeSlot (s : Fin n × Fin 2) : Slot n := (s.1,s.2.castSucc)

theorem include_injective : Function.Injective (includeSlot (n:=n)) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ (Fin.castSucc_injective 2 h₂)

theorem cofactor_rank {p : Fin n × Fin 2 → ℝ} (hp : AlgebraicIndependent ℚ p)
    (E : Family (Edge n)) : rowRank ℝ (row p) E = cofactor n E := by
  let B := MvPolynomial (Fin n × Fin 2) ℚ
  let x : Fin n × Fin 2 → B := MvPolynomial.X
  let φ : B →+* ℝ := (aeval p).toRingHom
  let ι : B →+* Poly n := (rename includeSlot).toRingHom
  let ψ := (algebraMap (Poly n) (FieldAt n)).comp ι
  have hi : Function.Injective ι := rename_injective includeSlot include_injective
  have hj : Function.Injective ψ := (IsFractionRing.injective (Poly n) (FieldAt n)).comp hi
  have he : Function.Injective φ := hp
  have le := generic_bound (row x) φ ψ hj E
  have ge := generic_bound (row x) ψ φ he E
  have eval : φ ∘ x = p := by funext s; exact aeval_X p s
  have generic : ψ ∘ x = fun s => pos s.1 s.2.castSucc := by
    funext s
    exact congrArg (algebraMap (Poly n) (FieldAt n)) (rename_X includeSlot s)
  simp only [map_row,eval,generic] at le ge
  exact le.antisymm ge

theorem ranks {x : Slot n → ℝ} {p : Fin n × Fin 2 → ℝ}
    (hx : AlgebraicIndependent ℚ x) (hp : AlgebraicIndependent ℚ p)
    (E : Family (Edge n)) :
    rowRank ℝ (One.testRow false x) E = rowRank ℝ (row p) E := by
  rw [Placement.spatial_rank hx,cofactor_rank hp,Graver.ranks]

end Graver.Planar

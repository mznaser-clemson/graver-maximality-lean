import Graver.Sharing.Rates
noncomputable section
namespace Graver.Sharing
open Spokes Complete Finset Module Stack Bridge Generic Spatial Isolated
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
variable {n : ℕ}

theorem test {K F Z : Type} [Field K] [Field F] [Algebra F K] [CharZero K]
    [AddCommGroup Z] [Module K Z] (E A : Basis J K Z) (r : J → J → F)
    (rep : ∀ i, A i = lift E (algebraMap F K ∘ r i))
    (D : Z →ₗ[K] Rate K Z)
    (old : ∀ i j, evalPair D (A i) (A j) ∈ Set.range (algebraMap F K))
    (z₀ : Fin 3 → K) (fresh : AlgebraicIndependent F z₀)
    (zero : evalPair D (lift E (bary z₀)) (lift E (bary z₀)) = 0) (x y : Z) :
    evalPair D x y = 0 := by
  obtain ⟨c,hc⟩ := rebase (algebraMap F K) E A r rep
  let U := Basis.singleton Unit K
  let N := ((D).flip + D).compr₂ (LinearMap.lsmul K K)
  have value (z t : Z) (d : K) :
      N z t d = evalPair (D) z t * d := rfl
  have prev : OldQ (algebraMap F K) N A U := by
    intro m
    choose e he using old
    exact ⟨e,fun i j => by rw [value,← he]; simp [U]⟩
  have orig := rebaseQ (algebraMap F K) N E A U c hc prev
  have z0 : N (lift E (bary z₀)) (lift E (bary z₀)) = 0 := by
    apply LinearMap.ext
    intro d
    rw [value,zero,zero_mul,LinearMap.zero_apply]
  have all (z : Z) : evalPair (D) z z = 0 := by
    have q := vanishDiagonal (F:=F) N E U orig z₀ fresh z0 z
    simpa only [value,mul_one,LinearMap.zero_apply] using LinearMap.congr_fun q 1
  have sum := all (x+y)
  have xx := all x
  have yy := all y
  simp only [evalPair,map_add,LinearMap.add_apply] at sum xx yy ⊢
  linear_combination (sum - xx - yy) / 2


theorem quadratic (v : Fin (n+1)) (a : J → Fin (n+1)) (off : ∀ i, a i ≠ v)
    (A : Basis J (FieldAt (n+1)) (Col (n+1))) (hA : ∀ i, A i = P (a i))
    (T : Col (n+1) →ₗ[FieldAt (n+1)] Generic.V (n+1))
    (old : ∀ i j, evalPair (dualize T) (P (a i)) (P (a j)) ∈ Set.range (renameField v))
    (zero : evalPair (dualize T) (P v) (P v) = 0) (x y : Col (n+1)) :
    evalPair (dualize T) x y = 0 := by
  letI := (renameField v).toAlgebra
  obtain ⟨E,hE⟩ := tetra_basis (n+1)
  choose s hs using fun i => Fin.exists_succAbove_eq (off i)
  let r (i : J) := bary (pos (s i))
  have rep (i : J) : A i = lift E (renameField v ∘ r i) := by
    have eq : renameField v ∘ r i = bary (pos (a i)) := by
      funext j
      cases j using Fin.cases <;> simp [r,bary,rename_pos,hs]
    rw [eq,hA,hE]
  refine test (F:=FieldAt n) E A r rep (dualize T) ?_ (pos v) (Generic.independent v) ?_ x y
  · intro i j
    rw [hA,hA]
    exact old i j
  rw [← hE]
  exact zero

end Graver.Sharing

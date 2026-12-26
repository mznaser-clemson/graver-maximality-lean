import Graver.Graph
import Mathlib.Data.Matrix.Rank

/-! Polynomial specialization cannot increase rank. In particular,
a single successful specialization suffices for an independence test. -/
namespace Graver
open Spokes Matrix Submodule Module
variable {E I R K L : Type} [CommRing R] [Field K] [Field L] [Fintype E] [Fintype I]

theorem rank_specialize (p : Matrix E I R) (φ : R →+* K) (ψ : R →+* L)
    (inj : Function.Injective ψ) : (p.map φ).rank ≤ (p.map ψ).rank := by
  classical
  let M := p.map φ
  obtain ⟨J,u,hu,su,li⟩ := exists_linearIndependent' K M.row
  letI := Fintype.ofInjective u hu
  let N := M.submatrix u id
  have rankN : N.rank = Fintype.card J := LinearIndependent.rank_matrix (M := N) li
  have rankM : M.rank = Fintype.card J := by
    rw [M.rank_eq_finrank_span_row,← su,finrank_span_eq_card li]
  obtain ⟨H,v,hv,sv,col⟩ := exists_linearIndependent' K N.col
  letI := Fintype.ofInjective v hv
  have eq : Fintype.card J = Fintype.card H := by
    rw [← rankN,N.rank_eq_finrank_span_cols,← sv,finrank_span_eq_card col]
  let e := Fintype.equivOfCardEq eq
  let A : Matrix J J R := p.submatrix u (v ∘ e)
  have invert : IsUnit (φ.mapMatrix A) := by
    rw [← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff]
    exact col.comp e e.injective
  have nz : A.det ≠ 0 := by
    intro hz
    have ne := (Matrix.isUnit_iff_isUnit_det _ |>.mp invert).ne_zero
    rw [← φ.map_det,hz,map_zero] at ne
    contradiction
  have good : IsUnit (ψ.mapMatrix A) := by
    rw [Matrix.isUnit_iff_isUnit_det,← ψ.map_det,isUnit_iff_ne_zero]
    exact fun h => nz (inj (h.trans (map_zero ψ).symm))
  have le := (p.map ψ).cRank_submatrix_le u (v ∘ e)
  have b := Cardinal.toNat_le_toNat le (by
    exact lt_of_le_of_lt (Matrix.cRank_le_card_height (p.map ψ)) (Cardinal.nat_lt_aleph0 _))
  rw [Matrix.cRank_toNat_eq_rank,Matrix.cRank_toNat_eq_rank] at b
  change (ψ.mapMatrix A).rank ≤ _ at b
  rw [Matrix.rank_of_isUnit _ good] at b
  exact rankM.le.trans b

theorem generic_bound (p : E → I → R) (φ : R →+* K) (ψ : R →+* L)
    (inj : Function.Injective ψ) (S : Family E) :
    rowRank K (fun e i => φ (p e i)) S ≤ rowRank L (fun e i => ψ (p e i)) S := by
  classical
  let A : Matrix {e // S e} I R := Matrix.of (fun e i => p e.val i)
  have h := rank_specialize A φ ψ inj
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row] at h
  have hr {F : Type} [Field F] (f : R →+* F) :
      Set.range (A.map f).row = (fun e i => f (p e i)) '' {e | S e} := by
    ext y
    constructor
    · rintro ⟨e,rfl⟩
      exact ⟨e.val,e.property,rfl⟩
    · rintro ⟨e,he,rfl⟩
      exact ⟨⟨e,he⟩,rfl⟩
  rw [hr,hr] at h
  exact h
end Graver


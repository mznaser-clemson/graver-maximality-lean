import Graver.TraceBuild.Price
import Graver.Boundary.Nine
/-! # Reduction of a realized polynomial boundary line to an independent graph -/
noncomputable section
namespace Graver.TraceBuild
open Spokes Complete Finset Module Submodule Comparison FlatProof Boundary
open scoped Classical
set_option maxHeartbeats 500000
variable {n : ℕ} {S T U : Finset (Fin n)} {v c u : Fin n}
    {G F : Family (Edge n)} {e : Edge n}


theorem basis {A B : Family (Edge n)} (sub : incl A B) (free : cofactor n A = size A)
    (fuel : ℕ) (bound : cofactor n B ≤ cofactor n A + fuel) :
    ∃ F, incl A F ∧ incl F B ∧ cofactor n F = size F ∧ cofactor n F = cofactor n B := by
  induction fuel generalizing A with
  | zero => exact ⟨A,fun _ h => h,sub,free,Nat.le_antisymm ((cofactor n).mono sub) (by omega)⟩
  | succ k ih =>
    rcases ((cofactor n).mono sub).eq_or_lt with eq | lt
    · exact ⟨A,fun _ h => h,sub,free,eq⟩
    obtain ⟨e,he,h⟩ := (cofactor n).augment Finset.univ.toList (fun e _ => by simp) lt
    have hn : ¬ A e := by
      intro ha
      have := (cofactor n).spans_of_mem ha
      unfold Spokes.Rank.spans at this
      omega
    have hs : incl (add A e) B := by
      rintro i (hi|rfl)
      · exact sub i hi
      · exact he
    obtain ⟨F,hs',hB,hc,hr⟩ := ih hs (by rw [Graver.grows hn]; omega) (by omega)
    exact ⟨F,fun i m => hs' i (.inl m),hB,hc,hr⟩

theorem Line.realized (L : Line T U) (q : (Slot n → FieldAt n) →ₗ[FieldAt n] FieldAt n)
    (zero : ∀ x ∈ forms G, q x = 0)
    (values : ∀ e, onSet T e → q (Zero.row true e) = L.pval e) :
    L.present (join G (fixedPart T U)) := by
  have ker : L.system (join G (fixedPart T U)) ≤ LinearMap.ker q := by
    refine sup_le (span_le.mpr ?_) (span_le.mpr ?_)
    · rintro _ ⟨e,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker]
      by_cases h : onSet T e
      · rw [L.vector_eq h,map_sub,map_smul,map_smul,values _ h,values _ L.pivot_mem,
          smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
      rw [L.vector_zero h,map_zero]
    · rintro _ ⟨e,he,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker]
      rcases he with h|h
      · exact zero _ (member h)
      rw [values e h.1]
      exact by_contra (fun ne => h.2 ((L.nonzero _).mp ne))
  intro bad
  have hz := LinearMap.mem_ker.mp (ker bad)
  rw [values _ L.pivot_mem] at hz
  exact (L.nonzero _).mpr L.nz hz

theorem Line.reduce (L : Line T U) (six : T.card = 6) (count : size (fixedPart T U) = 9)
    (free : cofactor n (fixedPart T U) = size (fixedPart T U)) {t : ℕ} (cap : t ≤ 2)
    (small : price T G ≤ cofactor n G + t) (ok : L.present (join G (fixedPart T U))) :
    ∃ P : Trace T, ∃ F, Case P F ∧ active F ⊆ active G ∪ T ∧ price T F ≤ cofactor n F + t ∧
      (∀ X, P.test X ≤ price T X) := by
  let B := join G (fixedPart T U)
  obtain ⟨F,core,sub,fr,eq⟩ := basis (B:=B) (fun _ h => .inr h) free (cofactor n B) (by omega)
  have h9 : 9 ≤ size (induced F T) := by
    rw [← count]
    exact size_mono (fun e h => ⟨core e h,h.1⟩)
  have low : cofactor n G ≤ cofactor n F := by
    rw [eq]
    exact (cofactor n).mono (fun _ h => .inl h)
  have cheap : price T F ≤ price T G := by
    apply (cofactor n).mono
    rintro e (h|h)
    · rcases sub e h with m | m
      · exact .inl m
      · exact .inr m.1
    exact .inr h
  refine ⟨L.trace six count,F,⟨fr,h9,fun m => ok (L.increasing sub m),by omega⟩,?_,by omega,?_⟩
  · intro i hi
    obtain ⟨e,he,touch⟩ := has.mp hi
    rcases sub e he with m|m
    · exact mem_union_left _ (has.mpr ⟨e,m,touch⟩)
    exact mem_union_right _ (inside m.1 touch)
  intro X
  have sub' : L.system X ≤ forms (join X (onSet T)) := by rw [L.recover X]; exact le_sup_left
  exact Submodule.finrank_mono sub'

theorem build (five : S.card = 5) (off : v ∉ S) (hc : c ∈ S) {t : ℕ} (cap : t ≤ 2)
    (small : price (insert v S) G ≤ cofactor n G + t) (p : Edge n → Poly n)
    (q : (Slot n → FieldAt n) →ₗ[FieldAt n] FieldAt n)
    (fixed : ∀ u ∉ insert v S, ∀ z e, MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n))
      (Crossing.draw u z) (p e) = algebraMap (Poly n) (FieldAt n) (p e))
    (supp : ∀ e, p e ≠ 0 ↔ onSet (S.erase c) e)
    (zero : ∀ x ∈ rows (FieldAt n) (Zero.row true) G, q x = 0)
    (values : ∀ e, onSet (insert v S) e → q (Zero.row true e) = algebraMap (Poly n) (FieldAt n) (p e)) :
    ∃ P : Trace (insert v S), ∃ F, Case P F ∧ active F ⊆ active G ∪ insert v S ∧
      price (insert v S) F ≤ cofactor n F + t ∧ (∀ X, P.test X ≤ price (insert v S) X) := by
  have cnt : 1 < (S.erase c).card := by rw [card_erase_of_mem hc,five]; decide
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp cnt
  have pick : ∃ e, onSet (S.erase c) e := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨⟨(a,b),lt⟩,ha,hb⟩
    exact ⟨⟨(b,a),lt⟩,hb,ha⟩
  obtain ⟨e,he⟩ := pick
  let L : Line (insert v S) (S.erase c) := ⟨p,e,
    fun _ m => mem_insert_of_mem (mem_erase.mp m).2,he,by
      intro u out z i
      have eq := fixed u out z i
      convert eq using 4
      exact Subsingleton.elim _ _,supp⟩
  obtain ⟨count,free⟩ := nine five off hc
  exact L.reduce (by rw [card_insert_of_not_mem off,five]) count free cap small
    (L.realized q zero values)

end Graver.TraceBuild

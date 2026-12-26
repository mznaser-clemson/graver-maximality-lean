import Graver.CofactorFan.CfStar
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Collapse the apex onto a neighbor along one of the old lines.
The row on that old line survives in the rank bound even at collapse. -/
noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan MvPolynomial
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

def slide (i l : Fin n) (t : FieldAt n) (j : Fin 3) := pos l j + t * (pos i j - pos l j)

theorem nonzero (v : Fin n) (j : Fin 3) : pos v j ≠ 0 ∧ pos v j ≠ 1 := by
  let ψ := algebraMap (Poly n) (FieldAt n)
  have inj := IsFractionRing.injective (Poly n) (FieldAt n)
  constructor
  · intro h
    exact X_ne_zero (v,j) (inj (h.trans (map_zero ψ).symm))
  intro h
  have eq : (X (v,j) : Poly n) = 1 := inj (h.trans (map_one ψ).symm)
  have hz := congrArg (eval (fun _ => (0 : ℚ))) eq
  simp at hz

theorem path (ne : v ≠ i) (out : v ≠ l) (A : Extra v) (G : Family (Graver.Edge n)) :
    Module.finrank (FieldAt n) (A.placed G (pos l)) ≤
      Module.finrank (FieldAt n) (A.placed G (slide i l (pos v 2))) := by
  let ψ := algebraMap (Poly n) (FieldAt n)
  let φ := eval₂Hom (algebraMap ℚ (FieldAt n)) (Crossing.draw v 0)
  let m : Slot n → Poly n := fun s => if s.1 = v then
    X (l,s.2) + X (v,(2 : Fin 3)) * (X (i,s.2) - X (l,s.2)) else X s
  let both := Sum.elim A.poly (testRow true m)
  have h := generic_bound both φ ψ (IsFractionRing.injective _ _) (Extra.ground G)
  have aux (τ : Poly n →+* FieldAt n) (q : Crossing.V (FieldAt n))
      (fix : ∀ e s, τ (A.poly e s) = A.vec e s) (p : τ ∘ m = Crossing.draw v q) :
      rows (FieldAt n) (fun e s => τ (both e s)) (Extra.ground G) = A.placed G q := by
    unfold Extra.placed Crossing.placed rows Extra.space
    rw [← Submodule.span_union]
    apply congrArg (span (FieldAt n))
    have a (e) : (fun s => τ (both (.inl e) s)) = A.vec e := funext (fix e)
    have b (e) : (fun s => τ (both (.inr e) s)) = testRow true (Crossing.draw v q) e := by
      funext s
      change τ (testRow true m e s) = _
      rw [eval_row,p]
    ext z
    constructor
    · rintro ⟨e|e,r,rfl⟩
      · exact .inl ⟨e,(a e).symm⟩
      exact .inr ⟨e,r,(b e).symm⟩
    rintro (⟨e,rfl⟩|⟨e,r,rfl⟩)
    · exact ⟨.inl e,trivial,a e⟩
    exact ⟨.inr e,r,b e⟩
  have left : φ ∘ m = Crossing.draw v (pos l) := by
    funext s
    have ev (t : Slot n) : φ (X t) = Crossing.draw v 0 t := eval₂Hom_X' _ _ _
    simp only [Function.comp_apply,m]
    split <;> rename_i eq <;> simp [ev,Crossing.draw,ne.symm,out.symm,eq]
  have right : ψ ∘ m = Crossing.draw v (slide i l (pos v 2)) := by
    funext s
    simp only [Function.comp_apply,m,Crossing.draw]
    split
    · rw [map_add,map_mul,map_sub]; rfl
    · rfl
  change Module.finrank (FieldAt n) (rows _ (fun e s => φ (both e s)) (Extra.ground G)) ≤
    Module.finrank (FieldAt n) (rows _ (fun e s => ψ (both e s)) (Extra.ground G)) at h
  have fix : ∀ e s, φ (A.poly e s) = A.vec e s := by
    intro e s
    have h' := A.fixed 0 e s
    unfold φ Extra.vec
    refine Eq.trans ?_ h'
    congr 2
    exact Subsingleton.elim _ _
  rw [aux φ _ fix left,aux ψ _ (fun _ _ => rfl) right] at h
  exact h

theorem parallel {t : FieldAt n} (nz : t ≠ 0) (no : t ≠ 1)
    (u : touches e i) (w : touches e l) (ne : i ≠ l) :
    Crossing.Parallel (slide i l t) (pos e.val.1) (pos e.val.2) := by
  have h : Crossing.Parallel (slide i l t) (pos i) (pos l) := by
    refine ⟨⟨(t - 1)^2,pow_ne_zero _ (sub_ne_zero.mpr no),?_⟩,
      ⟨t^2,pow_ne_zero _ nz,?_⟩⟩ <;> funext j <;>
      simp only [square,Pi.sub_apply,slide,Pi.smul_apply,smul_eq_mul] <;>
      split_ifs <;> ring
  rcases u with u|u <;> rcases w with w|w
  · exact (ne (u.symm.trans w)).elim
  · rw [u,w]; exact h
  · rw [u,w]
    have eq : square (pos l - pos i) = square (pos i - pos l) := by
      funext j
      simp only [square,Pi.sub_apply]
      split_ifs <;> ring
    unfold Crossing.Parallel at *
    rw [eq]
    exact h.symm
  exact (ne (u.symm.trans w)).elim

theorem limit (A : Extra v) (he : onSet (neighbors G v) e) (h : touches e l) :
    Module.finrank (FieldAt n) (A.placed (add G e) (pos l)) ≤ A.rank G := by
  let i := other l e
  let t := pos v 2
  let q := slide i l t
  have ne : v ≠ i := fun z => off_neighbors (z.symm ▸ inside he (other_hit h))
  have out : v ≠ l := fun z => off_neighbors (z.symm ▸ inside he h)
  apply (path ne out A (add G e)).trans
  apply le_trans _ (A.bound G q)
  apply Submodule.finrank_mono
  refine sup_le_sup_left (span_le.mpr ?_) _
  rintro _ ⟨g,m|eq,rfl⟩
  · exact subset_span ⟨g,m,rfl⟩
  subst g
  have eq : testRow true (Crossing.draw v q) e = row true e := by
    have a : e.val.1 ≠ v := fun z => off_neighbors (z ▸ he.1)
    have b : e.val.2 ≠ v := fun z => off_neighbors (z ▸ he.2)
    simp [testRow,spoke,Crossing.draw,a,b]
    rfl
  rw [eq]
  exact Crossing.recover q e ((graph_adj _ _ _).mp he.1) ((graph_adj _ _ _).mp he.2)
    (parallel (nonzero v 2).1 (nonzero v 2).2 (other_hit h) h (other_ne h))

end Graver.BadLine

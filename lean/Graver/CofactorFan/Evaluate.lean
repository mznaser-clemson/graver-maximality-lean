import Graver.CofactorFan.Extra

/-! Specialization with extra rows and the three-column projection estimate. -/
noncomputable section
namespace Graver.CofactorFan.Extra
open Spokes Complete Finset Comparison Midpoint Zero One Submodule
open scoped Classical
set_option maxHeartbeats 700000
variable {n : ℕ} {v : Fin n} {G : Family (Graver.Edge n)}
variable (A : Extra v)

def placed (G : Family (Graver.Edge n)) (q : Crossing.V (FieldAt n)) :=
  A.space ⊔ Crossing.placed G v q

def ground (G : Family (Graver.Edge n)) : Family (Graver.Edge n ⊕ Graver.Edge n) :=
  Sum.elim (fun _ => True) G

def both := Sum.elim A.poly (testRow true MvPolynomial.X)

theorem evaluated (G : Family (Graver.Edge n)) (φ : Poly n →+* FieldAt n)
    (p : Slot n → FieldAt n) (hp : φ ∘ MvPolynomial.X = p)
    (fix : ∀ e s, φ (A.poly e s) = A.vec e s) :
    rows (FieldAt n) (fun e s => φ (A.both e s)) (ground G) =
      A.space ⊔ rows (FieldAt n) (testRow true p) G := by
  unfold rows space
  rw [← Submodule.span_union]
  apply congrArg (span (FieldAt n))
  have a (e) : (fun s => φ (A.both (.inl e) s)) = A.vec e := funext (fix e)
  have b (e) : (fun s => φ (A.both (.inr e) s)) = testRow true p e := by
    funext s
    change φ (testRow true MvPolynomial.X e s) = _
    rw [eval_row,hp]
  ext z
  constructor
  · rintro ⟨e|e,m,rfl⟩
    · exact .inl ⟨e,(a e).symm⟩
    exact .inr ⟨e,m,(b e).symm⟩
  rintro (⟨e,rfl⟩|⟨e,m,rfl⟩)
  · exact ⟨.inl e,trivial,a e⟩
  exact ⟨.inr e,m,b e⟩

theorem bound (G : Family (Graver.Edge n)) (q : Crossing.V (FieldAt n)) :
    Module.finrank (FieldAt n) (A.placed G q) ≤ A.rank G := by
  let ψ := algebraMap (Poly n) (FieldAt n)
  let φ := MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n)) (Crossing.draw v q)
  have h := generic_bound A.both φ ψ (IsFractionRing.injective _ _) (ground G)
  change Module.finrank (FieldAt n) (rows _ (fun e s => φ (A.both e s)) (ground G)) ≤
    Module.finrank (FieldAt n) (rows _ (fun e s => ψ (A.both e s)) (ground G)) at h
  rw [evaluated A G φ (Crossing.draw v q) (funext (fun _ => MvPolynomial.eval₂Hom_X' _ _ _))
      (A.fixed q),evaluated A G ψ _ rfl (fun _ _ => rfl)] at h
  exact h

theorem silent : A.space ≤ LinearMap.ker (project v) := by
  apply span_le.mpr
  rintro _ ⟨e,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  change A.vec e (v,i) = 0
  rw [vec,A.off,map_zero]

theorem price {B : Family (Graver.Edge n)} {q : Crossing.V (FieldAt n)}
    (sub : rows (FieldAt n) (row true) B ≤ A.placed G q)
    (off : ∀ e, B e → ¬ touches e v)
    (f : Fin 3 → Fin 3 → FieldAt n) (li : LinearIndependent (FieldAt n) f)
    (lift : ∀ i, ∃ y ∈ Crossing.placed G v q, project v y = f i) :
    A.rank B + 3 ≤ A.rank G := by
  have h : A.system B ≤ A.placed G q := sup_le le_sup_left sub
  have z : A.system B ≤ LinearMap.ker (project v) := by
    refine sup_le A.silent (span_le.mpr ?_)
    rintro _ ⟨e,m,rfl⟩
    exact block_off true (off e m)
  apply (gain v _ _ h z _ li ?_).trans (A.bound G q)
  intro i
  obtain ⟨y,hy,eq⟩ := lift i
  exact ⟨y,mem_sup_right hy,eq⟩

end Graver.CofactorFan.Extra

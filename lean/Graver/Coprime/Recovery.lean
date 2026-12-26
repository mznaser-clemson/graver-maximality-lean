import Graver.Coprime.Persistence

/-! # Recover the moving dual basis from the two test rows

The raw basis vectors are rational in the original placement even if
the frame chosen to express the four anchors contains arbitrary reals.
Only the factorization at the base point is used.
-/
noncomputable section
namespace Graver.Deletion.Coprime.Persistence
open Cross Common Filter Graver.Divisor MvPolynomial
open scoped Topology

variable {σ : Type*} {F : Motion → σ → ℝ} {x : Motion}

theorem reciprocal (H : Generic F x) {f : Motion → ℝ} (hf : Regular F x f)
    (n : f x ≠ 0) : Regular F x (fun y => (f y)⁻¹) := by
  have hn := nz_near H hf n
  obtain ⟨p,q,h⟩ := hf
  refine ⟨q,p,?_⟩
  filter_upwards [h,hn] with y hy ny
  rw [← hy.2,inv_mul_cancel_left₀ ny]
  exact ⟨mul_ne_zero ny hy.1,rfl⟩

variable {M : FieldMap} {A B : Coprime.Test} {c d : Vec} {P Q : Covector}

theorem unit_rate {T : Rate} (ht : T ≠ 0) :
    ∃ i : Fin 3, T (Pi.single i 1) ≠ 0 := by
  by_contra! h
  apply ht
  apply LinearMap.ext
  intro s
  have eq : ∑ j, s j • (Pi.single j (1 : ℝ) : Motion) = s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← eq,map_sum]
  simp [h]

/-- The regular columns U are written in the raw basis. E converts
them to the anchor basis. The test evaluations a,b at the four anchors
need only agree with the normalized rows at the base placement. -/
theorem recover_dual (D : Coefficients M A B c d P Q)
    (H : Generic F x) (U : Fin 4 → Field) (E : Projective.Change)
    (a b : Fin 4 → Fin 3 → Motion → ℝ)
    (ru : ∀ i, RegularMap F x (U i))
    (ra : ∀ i j, Regular F x (a i j)) (rb : ∀ i j, Regular F x (b i j))
    (ea : ∀ i j, a i j x = A (basisFrame i) (Pi.single j 1))
    (eb : ∀ i j, b i j x = B (basisFrame i) (Pi.single j 1))
    (eu : ∀ i s, E (U i x s) = coordinates (M s (basisFrame i))) :
    ∃ w r : Motion → Vec, RegularVec F x w ∧ RegularVec F x r ∧
      E (w x) = coordinates P ∧ E (r x) = coordinates Q := by
  obtain ⟨j,hj⟩ := unit_rate (D.tn 0)
  obtain ⟨k,hk⟩ := unit_rate (D.tn 1)
  let det := fun y => a 0 j y * b 1 k y - a 1 k y * b 0 j y
  have dn : det x ≠ 0 := by
    have eq : det x = (D.h 0 * D.k 1 - D.h 1 * D.k 0) *
        D.t 0 (Pi.single j 1) * D.t 1 (Pi.single k 1) := by
      simp only [det,ea,eb,D.ea,D.eb,LinearMap.smul_apply,smul_eq_mul]
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (D.distinct_lines 0 1 (by decide)) hj) hk
  have rd : Regular F x det := ((ra 0 j).mul (rb 1 k)).sub ((ra 1 k).mul (rb 0 j))
  have ri := reciprocal H rd dn
  have u (i l) : E (U i x (Pi.single l 1)) =
      a i l x • coordinates P + b i l x • coordinates Q := by
    rw [eu,D.fac,ea,eb]
    funext m
    simp [coordinates]
  refine ⟨_,_,RegularVec.smul ri
    ((RegularVec.smul (rb 1 k) (ru 0 j)).sub (RegularVec.smul (rb 0 j) (ru 1 k))),
    RegularVec.smul ri
    ((RegularVec.smul (ra 0 j) (ru 1 k)).sub (RegularVec.smul (ra 1 k) (ru 0 j))),?_,?_⟩
  · simp only [map_smul,map_sub,u]
    apply (inv_smul_eq_iff₀ dn).mpr
    unfold det
    module
  · simp only [map_smul,map_sub,u]
    apply (inv_smul_eq_iff₀ dn).mpr
    unfold det
    module

/-- Produce a persistence chart directly from the four lifted position maps
and raw test data. Equality of the tangent images at the base point
follows from using the original motion frame there. -/
theorem chart_exists (D : Coefficients M A B c d P Q)
    (H : Generic F x) (U : Fin 4 → Field) (E : Projective.Change)
    (a b : Fin 4 → Fin 3 → Motion → ℝ)
    (ru : ∀ i, RegularMap F x (U i))
    (ra : ∀ i j, Regular F x (a i j)) (rb : ∀ i j, Regular F x (b i j))
    (ea : ∀ i j, a i j x = A (basisFrame i) (Pi.single j 1))
    (eb : ∀ i j, b i j x = B (basisFrame i) (Pi.single j 1))
    (eu : ∀ i s, E (U i x s) = coordinates (M s (basisFrame i)))
    (curve : Fin 4 → Motion → Vec)
    (smooth : ∀ i, ContDiffAt ℝ 2 (curve i) x)
    (initial : ∀ i s, columnAt (curve i) s x = E (U i x s))
    (covers : ∀ i, ∀ᶠ y in 𝓝 x, ∀ u, ∃ s, E (U i y s) = columnAt (curve i) u y) :
    ∃ C : Chart D σ, C.x = x ∧ C.F = F ∧ C.E = (fun _ => E) := by
  obtain ⟨w,r,hw,hr,p,q⟩ := recover_dual D H U E a b ru ra rb ea eb eu
  have smoothE : Differentiable ℝ E := by
    have h (v : Vec) : E v = ∑ i, v i • E (basisFrame i) := expand E.toLinearMap v
    intro v
    change DifferentiableAt ℝ (fun u => E u) v
    rw [funext h]
    simp only [Fin.sum_univ_four]
    fun_prop
  have atPoint (i s) : columnAt (curve i) s x =
      D.t i s • (D.h i • coordinates P + D.k i • coordinates Q) := by
    rw [initial,eu,D.fac,D.ea,D.eb]
    funext j
    simp [coordinates]
    ring
  exact ⟨⟨F,x,H,U,ru,w,r,hw,hr,fun _ => E,
    smoothE.differentiableAt.comp x (hw.differentiable H.smooth),
    smoothE.differentiableAt.comp x (hr.differentiable H.smooth),
    p,q,curve,smooth,atPoint,fun i s => ⟨s,(initial i s).symm⟩,covers⟩,
    rfl,rfl,rfl⟩

end Graver.Deletion.Coprime.Persistence

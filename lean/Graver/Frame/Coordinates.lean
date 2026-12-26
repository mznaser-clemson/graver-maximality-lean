import Graver.Bridge.Barycentric
import Graver.Deletion.Cross

/-! Four generic homogeneous columns form a frame. Additional columns
avoid the coordinate hyperplanes and every two by two bracket vanishes
only on a proper determinant locus. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Finset MvPolynomial

variable {n : ℕ} {p : Slot n → ℝ} {v i j : Fin n}

private def columns (a : Fin 4 → Fin n) : Matrix (Fin 4) (Fin 4) (Poly n) :=
  Matrix.of fun i j => ![MvPolynomial.X (a j,0),MvPolynomial.X (a j,1),
    MvPolynomial.X (a j,2),1] i

private theorem evalColumns (a : Fin 4 → Fin n) (p : Slot n → ℝ) (j : Fin 4) :
    (aeval p).mapMatrix (columns a) *ᵥ basisFrame j = columnAt p (a j) := by
  have eq : basisFrame j = Pi.single j 1 := by funext t; simp [basisFrame,Pi.single_apply,eq_comm]
  rw [eq,mulVec_single_one]
  funext k
  change aeval p (columns a k j) = _
  fin_cases k <;> simp [columns,columnAt,Divisor.point,Divisor.selectSlots,slots]


private theorem detColumns (gen : AlgebraicIndependent ℚ p) (a : Fin 4 → Fin n)
    (inj : Function.Injective a) : ((aeval p).mapMatrix (columns a)).det ≠ 0 := by
  let q : Slot n → ℝ := fun s => if s.1 = a s.2.castSucc then 1 else 0
  let A := (aeval q).mapMatrix (columns a)
  have top (k : Fin 3) : A k.castSucc = Pi.single k.castSucc 1 := by
    funext j
    change aeval q (columns a k.castSucc j) = _
    fin_cases k <;> simp [columns,q,inj.eq_iff,Pi.single_apply]
  have last (x : Vec) : (A *ᵥ x) 3 = x 0 + x 1 + x 2 + x 3 := by
    simp [mulVec,dotProduct,Fin.sum_univ_four,A,columns]
  have good : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y h
    have eq (k : Fin 3) : x k.castSucc = y k.castSucc := by
      have r := congrFun h k.castSucc
      change A k.castSucc ⬝ᵥ x = A k.castSucc ⬝ᵥ y at r
      rwa [top,single_dotProduct,single_dotProduct,one_mul,one_mul] at r
    have e0 : x 0 = y 0 := eq 0
    have e1 : x 1 = y 1 := eq 1
    have e2 : x 2 = y 2 := eq 2
    have e3 := congrFun h 3
    rw [last,last,e0,e1,e2] at e3
    funext k
    fin_cases k
    · exact e0
    · exact e1
    · exact e2
    · exact add_left_cancel e3
  rw [← AlgHom.map_det]
  intro bad
  have zero := gen.eq_zero_of_aeval_eq_zero _ bad
  apply (Matrix.isUnit_iff_isUnit_det _ |>.mp good).ne_zero
  unfold A
  rw [← AlgHom.map_det,zero,map_zero]

theorem fourColumns (gen : AlgebraicIndependent ℚ p) (a : Fin 4 → Fin n)
    (inj : Function.Injective a) :
    ∃ L : Vec ≃ₗ[ℝ] Vec, ∀ k, L (basisFrame k) = columnAt p (a k) := by
  let A := (aeval p).mapMatrix (columns a)
  have good : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (detColumns gen a inj))
  have inj' : Function.Injective A.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr good
  exact ⟨LinearEquiv.ofBijective A.mulVecLin
    ⟨inj',LinearMap.injective_iff_surjective.mp inj'⟩,evalColumns a p⟩

theorem anchorsOf (gen : AlgebraicIndependent ℚ p) (a : Fin 4 → Fin n)
    (inj : Function.Injective a) (off : ∀ k, a k ≠ v) : ∃ D : Anchors p v, D.a = a := by
  obtain ⟨L,hL⟩ := fourColumns gen a inj
  exact ⟨⟨a,off,L,hL⟩,rfl⟩

private theorem killsFour (gen : AlgebraicIndependent ℚ p) (a : Fin 4 → Fin n)
    (inj : Function.Injective a) (f : Vec →ₗ[ℝ] ℝ)
    (van : ∀ k, f (columnAt p (a k)) = 0) (z : Vec) : f z = 0 := by
  obtain ⟨L,hL⟩ := fourColumns gen a inj
  obtain ⟨x,rfl⟩ := L.surjective z
  change (f.comp L.toLinearMap) x = 0
  rw [expand]
  simp [hL,van]


private theorem replace {a : Fin 4 → Fin n} (inj : Function.Injective a)
    (hi : ∀ k, i ≠ a k) (k : Fin 4) :
    Function.Injective (fun t => if t = k then i else a t) := by
  intro s t e
  dsimp only at e
  split_ifs at e with hs ht ht
  · exact hs.trans ht.symm
  · exact (hi t e).elim
  · exact (hi s e.symm).elim
  · exact inj e

namespace Anchors

variable (D : Anchors p v)

theorem distinctLabels : Function.Injective D.a := by
  intro k l eq
  have h := D.L.injective (show D.L (basisFrame k) = D.L (basisFrame l) by
    rw [D.cols,D.cols,eq])
  by_contra kl
  have bad := congrFun h k
  simp [basisFrame,Ne.symm kl] at bad

theorem nonzeroCoordinate (gen : AlgebraicIndependent ℚ p)
    (hi : ∀ k, i ≠ D.a k) (k : Fin 4) : D.L.symm (columnAt p i) k ≠ 0 := by
  intro bad
  let f : Vec →ₗ[ℝ] ℝ := (LinearMap.proj k).comp D.L.symm.toLinearMap
  have h (t : Fin 4) : f (columnAt p (if t = k then i else D.a t)) = 0 := by
    split_ifs with tk
    · exact bad
    rw [← D.cols]
    change D.L.symm (D.L (basisFrame t)) k = 0
    simp [basisFrame,tk]
  have kill := killsFour gen _ (replace D.distinctLabels hi k) f h (D.L (basisFrame k))
  change D.L.symm (D.L (basisFrame k)) k = 0 at kill
  simp [basisFrame] at kill

theorem separated (gen : AlgebraicIndependent ℚ p) (ij : i ≠ j)
    (hi : ∀ k, i ≠ D.a k) (hj : ∀ k, j ≠ D.a k) :
    Cross.Separated (D.L.symm (columnAt p i)) (D.L.symm (columnAt p j)) := by
  intro k l kl bad
  let a := fun t => if t = k then i else D.a t
  have out (t : Fin 4) : j ≠ a t := by
    unfold a
    split_ifs
    · exact Ne.symm ij
    exact hj t
  let d := D.L.symm (columnAt p j)
  let f : Vec →ₗ[ℝ] ℝ := (Cross.bracket k l d).comp D.L.symm.toLinearMap
  have h (t : Fin 4) : f (columnAt p (if t = l then j else a t)) = 0 := by
    unfold a
    split_ifs with tl tk
    · change Cross.bracket k l d d = 0
      rw [bracket_apply,mul_comm,sub_self]
    · exact bad
    rw [← D.cols]
    change Cross.bracket k l d (D.L.symm (D.L (basisFrame t))) = 0
    simp [bracket_apply,basisFrame,tk,tl]
  have kill := killsFour gen _ (replace (replace D.distinctLabels hi k) out l) f h
    (D.L (basisFrame k))
  change Cross.bracket k l d (D.L.symm (D.L (basisFrame k))) = 0 at kill
  exact D.nonzeroCoordinate gen hj l (by simpa [basisFrame,kl,bracket_apply,d] using kill)

/-- All four coordinates of either extra column, and all six projected
brackets of the pair, are nonzero by one- and two-column replacements. -/
theorem coordinates (gen : AlgebraicIndependent ℚ p) (ij : i ≠ j)
    (hi : ∀ k, i ≠ D.a k) (hj : ∀ k, j ≠ D.a k) :
    (∀ k, D.L.symm (columnAt p i) k ≠ 0) ∧ (∀ k, D.L.symm (columnAt p j) k ≠ 0) ∧
      Cross.Separated (D.L.symm (columnAt p i)) (D.L.symm (columnAt p j)) :=
  ⟨D.nonzeroCoordinate gen hi,D.nonzeroCoordinate gen hj,D.separated gen ij hi hj⟩

end Anchors




end Graver.Deletion

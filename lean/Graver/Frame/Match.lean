import Graver.Coprime.Motions
import Graver.Coprime.Coordinates

/-! Matching raw homogeneous columns to the pulled physical columns
uses the fixed anchor inverse and a separate scale at each label. -/

noncomputable section
namespace Graver.Deletion.Coprime.Pinned
open Common Cross Projective Placement Realization Anchors Persistence

variable {n : ℕ} {z : Slot n → ℝ} {v : Fin n}

private theorem chart_column (K T : Change) (p : Slot n → ℝ)
    (hp : allowed (T.trans K).symm p) (i : Fin n) :
    weight (T.trans K).symm (xyz p i) •
      K.symm (Graver.Deletion.columnAt (chartPoint (T.trans K).symm p) i) = T (Graver.Deletion.columnAt p i) := by
  change _ • K.symm (Graver.Divisor.point (shiftPoint (T.trans K).symm (xyz p i))) = _
  rw [shifted_point (hp i),← map_smul]
  change K.symm (weight (T.trans K).symm (xyz p i) •
    (weight (T.trans K).symm (xyz p i))⁻¹ • K (T (Graver.Deletion.columnAt p i))) = _
  rw [smul_inv_smul₀ (hp i),K.symm_apply_apply]

/-- The six homogeneous columns in the raw chart and the physical
paths differ by one fixed change of coordinates and six nonzero scales.
The dual vectors pair exactly under the same change. -/
theorem graph_match (D : Anchors z v) (T : Change) (h : allowed (T.trans D.L) z)
    (p : Slot n → ℝ) (hp : allowed (T.trans D.L).symm p) (i j : Fin n) (w r : Vec) :
    let F := chartPoint (T.trans D.L).symm p
    Nonempty (Match (fun k => Graver.Deletion.columnAt F (D.a k))
      (fun k => scale T (basisFrame k) • T (Graver.Deletion.columnAt p (D.a k)))
      (Graver.Deletion.columnAt F i) (Graver.Deletion.columnAt F j) w r
      (scale T (D.position i) • T (Graver.Deletion.columnAt p i))
      (scale T (D.position j) • T (Graver.Deletion.columnAt p j))
      (dual D.L w) (dual D.L r)) := by
  let l := fun a => scale T (D.position a) * weight (T.trans D.L).symm (xyz p a)
  have nl (a) : l a ≠ 0 := mul_ne_zero (h a) (hp a)
  have col (a) : scale T (D.position a) • T (Graver.Deletion.columnAt p a) =
      l a • D.L.symm (Graver.Deletion.columnAt (chartPoint (T.trans D.L).symm p) a) := by
    unfold l
    rw [mul_smul,chart_column D.L T p hp]
  refine ⟨⟨D.L.symm,fun k => l (D.a k),l i,l j,fun k => nl (D.a k),nl i,nl j,
    ?_,col i,col j,dual_pairing D.L w,dual_pairing D.L r⟩⟩
  intro k
  have eq : D.position (D.a k) = basisFrame k := by
    rw [Anchors.position,← D.cols,D.L.symm_apply_apply]
  exact eq ▸ col (D.a k)

end Graver.Deletion.Coprime.Pinned

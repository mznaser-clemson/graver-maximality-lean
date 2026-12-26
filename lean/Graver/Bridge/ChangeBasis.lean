import Graver.Bridge.Coordinates
import Graver.Divisor.Generic
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Graver.Deletion.Coordinates
open Common Cross Coprime Module Matrix

def pull (L : Vec ≃ₗ[ℝ] Vec) (M : FieldMap) : FieldMap :=
  (L.symm.arrowCongr L.dualMap).toLinearMap.comp M

theorem pull_apply (L : Vec ≃ₗ[ℝ] Vec) (M : FieldMap) (s : Motion) (x y : Vec) :
    pull L M s x y = M s (L x) (L y) := rfl

theorem pull_rank (L : Vec ≃ₗ[ℝ] Vec) (M : FieldMap) (s : Motion) :
    finrank ℝ (LinearMap.range (M s + (M s).flip)) ≤
      finrank ℝ (LinearMap.range (pull L M s + (pull L M s).flip)) := by
  let f := M s + (M s).flip
  let g := pull L M s + (pull L M s).flip
  have sub (x : LinearMap.range f) : L.dualMap x.val ∈ LinearMap.range g := by
    obtain ⟨a,ha⟩ := x.property
    refine ⟨L.symm a,?_⟩
    rw [← ha]
    apply LinearMap.ext
    intro y
    change M s (L (L.symm a)) (L y) + M s (L y) (L (L.symm a)) =
      M s a (L y) + M s (L y) a
    rw [L.apply_symm_apply]
  let T : LinearMap.range f →ₗ[ℝ] LinearMap.range g :=
    (L.dualMap.toLinearMap.comp (LinearMap.range f).subtype).codRestrict _ sub
  have inj : Function.Injective T := by
    intro a b he
    exact Subtype.ext (L.dualMap.injective (congrArg Subtype.val he))
  exact LinearMap.finrank_le_finrank_of_injective inj

theorem eval_pull (L : Vec ≃ₗ[ℝ] Vec) (T : Test) (z : Vec) :
    Signed.evaluate (polynomials (T.comp L.toLinearMap)) z =
    Signed.evaluate (polynomials T) (L z) := by
  funext i
  simp only [Signed.evaluate,← pull_row,value]

variable {M : FieldMap} {A B : Test} {G : Vec → Prop} {g : Vec → Motion}

theorem restore (L : Vec ≃ₗ[ℝ] Vec) (R : Restored M A B G g) :
    Restored (pull L M) (A.comp L.toLinearMap) (B.comp L.toLinearMap)
      (fun z => G (L z)) (fun z => g (L z)) where
  openG := R.openG.preimage L.toLinearMap.continuous_of_finiteDimensional
  ne := by
    obtain ⟨z,hz⟩ := R.ne
    exact ⟨L.symm z,by simpa using hz⟩
  ind := by
    intro z hz
    unfold IndependentAt
    rw [eval_pull,eval_pull]
    exact R.ind _ hz
  ha z hz := R.ha _ hz
  hb z hz := R.hb _ hz
  kill := by
    intro z hz
    apply LinearMap.ext
    intro y
    rw [pull_apply,R.kill _ hz,LinearMap.zero_apply,LinearMap.zero_apply]
  sym z hz := (R.sym _ hz).trans (pull_rank _ _ _)

end Graver.Deletion.Coordinates

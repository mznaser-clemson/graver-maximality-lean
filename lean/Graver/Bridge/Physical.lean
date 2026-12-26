import Graver.Bridge.Branches
import Graver.Divisor.Pinned
import Graver.Coprime.Stationary

/-! Use the actual test rows at a pinned placement. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Coordinates Matrix

variable {σ : Type}
  {z : Divisor.Space σ} {V : Three → Divisor.Space σ}
  {M : FieldMap} {G : Vec → Prop} {g : Vec → Motion}

def actual (z : Divisor.Space σ) (V : Three → Divisor.Space σ)
    (i : Fin 3 → σ) : Test where
  toFun q :=
    { toFun := fun s => Divisor.testRows z V i q ⬝ᵥ s
      map_add' := fun s t => dotProduct_add _ s t
      map_smul' := by intro a s; simp [dotProduct_smul] }
  map_add' := by
    intro q u
    apply LinearMap.ext
    intro s
    simp [add_dotProduct]
  map_smul' := by
    intro a q
    apply LinearMap.ext
    intro s
    simp [smul_dotProduct]

theorem test_eval (i : Fin 3 → σ) (q : Vec) :
    Divisor.testRows z V i q = Signed.evaluate (polynomials (actual z V i)) q := by
  funext j
  have eq := evaluate_polynomials (actual z V i) q (Pi.single j 1)
  change Divisor.testRows z V i q ⬝ᵥ Pi.single j 1 = _ at eq
  simpa using eq

theorem actual_zero (i : Fin 3 → σ) :
    actual z V i (Divisor.point (Divisor.selectSlots i z)) = 0 := by
  have hz : Divisor.testRows z V i (Divisor.point (Divisor.selectSlots i z)) = 0 := by
    funext j
    simp [Divisor.testRows,Divisor.point,Divisor.selectSlots,vec3_dotProduct]
  apply LinearMap.ext
  intro s
  change Divisor.testRows z V i _ ⬝ᵥ s = 0
  rw [hz,zero_dotProduct]

structure Physical (z : Divisor.Space σ) (V : Three → Divisor.Space σ)
    (I : Fin 4 → Fin 3 → σ) (M : FieldMap) where
  L : Vec ≃ₗ[ℝ] Vec
  positions : ∀ k, L (basisFrame k) = Divisor.point (Divisor.selectSlots (I k) z)
  represents : ∀ k s q, M s (Divisor.point (Divisor.selectSlots (I k) z)) (Divisor.point q) =
    (q - Divisor.selectSlots (I k) z) ⬝ᵥ Divisor.selectSlots (I k) (V s)

variable {I : Fin 4 → Fin 3 → σ} {i j : Fin 3 → σ}

theorem Physical.span (h : Physical z V I M) :
    Submodule.span ℝ (Set.range (fun k => Divisor.point (Divisor.selectSlots (I k) z))) = ⊤ := by
  rw [← top_le_iff]
  intro y _
  obtain ⟨x,rfl⟩ := h.L.surjective y
  rw [← LinearEquiv.coe_coe,expand]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,(h.positions k).symm⟩)

theorem Physical.base (h : Physical z V I M)
    (R : Restored M (actual z V i) (actual z V j) G g)
    (fr : AnchorFrame M (actual z V i) (actual z V j)) :
    Divisor.AtBase z V I i j (polynomials (actual z V i)) (polynomials (actual z V j)) M := by
  have div := Coordinates.common fr.L
    ((restore fr.L R).common_divisor fr.data fr.transport)
  refine ⟨homogeneous _,homogeneous _,test_eval _,test_eval _,div,h.span,
    ⟨G,g,open_parameters G R.ne R.openG,?_,?_,R.kill,R.sym⟩,h.represents⟩
  · intro q hq
    rw [test_eval,test_eval]
    exact R.ind q hq
  · intro q hq
    exact ⟨R.ha q hq,R.hb q hq⟩

theorem impossible_pinned_tests [Fintype σ] [DecidableEq σ] (gen : AlgebraicIndependent ℚ z)
    (S : σ → Divisor.Equation σ) (u : Fin 3 → σ)
    (hn : (Divisor.atPoint (Divisor.jacobian S) z).det ≠ 0)
    (hV : ∀ s, Divisor.atPoint (Divisor.jacobian S) z *ᵥ V s = Divisor.freeSlots u s)
    (h : Physical z V I M) (R : Restored M (actual z V i) (actual z V j) G g)
    (fr : AnchorFrame M (actual z V i) (actual z V j)) : False :=
  Divisor.impossible_pinned gen S u hn hV (h.base R fr)

end Graver.Deletion

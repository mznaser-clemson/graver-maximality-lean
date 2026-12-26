import Graver.SixBridge.Graph
/-! # Old coefficients and the rank of the quadratic space -/
noncomputable section
namespace Graver.SixBridge
open Spokes Complete Finset Module Bridge Generic Stack Recipients Isolated Spatial
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {G F : Family (Edge n)} {i v : Fin n} {A B : Finset (Fin n)}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


namespace Data
variable (D : Data G i v)
section Old
variable {G : Family (Edge (n+1))} {i v : Fin (n+1)} (D : Data G i v)

theorem old_rate {a b : Fin (n+1)} (ha : a ∈ remain i v) (hb : b ∈ remain i v)
    (m : J) :
    -pairRate a b (D.q.move (Pi.basisFun _ J m)) ∈ Set.range (renameField v) := by
  by_cases h : a = b
  · exact ⟨0,by simp [h,pairRate]⟩
  obtain ⟨e,ea,eb⟩ := Recipients.between h
  have mem : completeRest i v e := by
    rcases ea with ea|ea <;> rcases eb with eb|eb
    · exact (h (ea.symm.trans eb)).elim
    · exact ⟨ea.symm ▸ ha,eb.symm ▸ hb⟩
    · exact ⟨eb.symm ▸ hb,ea.symm ▸ ha⟩
    exact (h (ea.symm.trans eb)).elim
  obtain ⟨t,ht⟩ := D.q.old m e mem
  exact ⟨-t,by rw [map_neg,ht,Twin.edge_rate h ea eb]⟩

theorem oldQ : OldQ (renameField v) (polar D.N) D.base (Pi.basisFun _ J) := by
  intro m
  choose t ht using fun j k =>
    D.old_rate (first_mem (D.mem j)) (first_mem (D.mem k)) m
  refine ⟨t,fun j k => ?_⟩
  rw [D.points,D.points,ht]
  exact (D.aa _ _ (D.mem j) _ (D.mem k)).symm

theorem oldM (b : second G i v) :
    OldD (renameField v) (D.M b).flip D.base (Pi.basisFun _ J) := by
  intro m
  choose t ht using fun j =>
    D.old_rate (first_mem (D.mem j)) (second_mem b.property) m
  refine ⟨t,fun j => ?_⟩
  rw [D.points,ht]
  exact (D.ab _ _ (D.mem j) b).symm

theorem old (U : Basis J (FieldAt (n+1)) (Col (n+1)))
    (hU : ∀ a, P a = lift U (bary (pos a))) :
    OldQ (renameField v) (polar D.N) U (Pi.basisFun _ J) ∧
      ∀ b, OldD (renameField v) (D.M b).flip U (Pi.basisFun _ J) := by
  choose s hs using fun j => Fin.exists_succAbove_eq (mem_erase.mp (D.mem j)).1
  let r (j : J) := bary (pos (s j))
  have rep (j : J) : D.base j = lift U (renameField v ∘ r j) := by
    have eq : renameField v ∘ r j = bary (pos (D.a j)) := by
      funext k
      cases k using Fin.cases <;> simp [r,bary,rename_pos,hs]
    rw [eq,D.points,hU]
  obtain ⟨c,hc⟩ := rebase (renameField v) U D.base r rep
  exact ⟨rebaseQ _ _ _ _ _ c hc D.oldQ,fun b => rebaseD _ _ _ _ _ c hc (D.oldM b)⟩

end Old

theorem nonzero : ∃ w, D.Q w (P v) (P v) ≠ 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    letI := (renameField v).toAlgebra
    obtain ⟨U,hU⟩ := tetra_basis (n+1)
    by_contra! all
    have z : polar D.N (lift U (bary (pos v))) (lift U (bary (pos v))) = 0 := by
      rw [← hU]
      exact LinearMap.ext all
    have eq := vanishDiagonal (F:=FieldAt n) _ U _ (D.old U hU).1 _ (Generic.independent v) z
    have zero (x y : Col (n+1)) : polar D.N x y = 0 := by
      have hz := eq (x+y)
      simp only [map_add,LinearMap.add_apply,eq,zero_add,add_zero] at hz
      have sym : polar D.N y x = polar D.N x y := add_comm _ _
      rw [sym] at hz
      apply LinearMap.ext
      intro m
      have h := DFunLike.congr_fun hz m
      simp only [LinearMap.add_apply,LinearMap.zero_apply] at h
      exact add_self_eq_zero.mp h
    have f (m : Plane (n+1)) : D.Q (D.project m) = 0 := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change polar D.N x y (D.project m) = 0
      rw [zero,LinearMap.zero_apply]
    have bad := D.injective (show (D.Q.comp D.project) (1,0) = (D.Q.comp D.project) (0,0) from (f (1,0)).trans (f (0,0)).symm)
    exact one_ne_zero (congrArg Prod.fst bad)

theorem rankQ : 3 ≤ finrank (FieldAt n) ↥(LinearMap.range D.Q) := by
  let K := LinearMap.ker D.Q
  have bot : D.E ⊓ K = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    exact (Submodule.mem_bot _).mpr (D.faithful hw.1 hw.2)
  have lt : D.E ⊔ K < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro eq
    obtain ⟨w,nz⟩ := D.nonzero
    have mem : w ∈ D.E ⊔ K := by rw [eq];trivial
    obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp mem
    apply nz
    rw [map_add,show D.Q t = 0 from ht,add_zero,D.at_point hu]
  have less : finrank (FieldAt n) ↥(D.E ⊔ K) <
      finrank (FieldAt n) ↥(⊤ : Submodule (FieldAt n) (Space n)) :=
    Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top] at less
  have eq := Submodule.finrank_sup_add_finrank_inf_eq D.E K
  rw [bot,finrank_bot,D.dim] at eq
  have r := LinearMap.finrank_range_add_finrank_ker (K:=FieldAt n) (V:=Space n) (V₂:=Form n) D.Q
  change finrank (FieldAt n) ↥(LinearMap.range D.Q) + finrank (FieldAt n) ↥K = _ at r
  omega

end Data
end Graver.SixBridge

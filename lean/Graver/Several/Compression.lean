import Graver.Mover.Graph
noncomputable section
namespace Graver.Several
open Spokes Complete Module Mover Bridge Isolated
open scoped Classical

theorem extract {K L : Type} [Field K] [Field L] (f : K →+* L) (s : L)
    (outside : s ∉ Set.range f) :
    ∃ p : L →+ K, (∀ a x, p (f a * x) = a * p x) ∧ p 1 = 0 ∧ p s = 1 := by
  letI := f.toAlgebra
  let S : Submodule K L := Submodule.span K ({1} : Set L)
  have ne : S.mkQ s ≠ 0 := by
    intro eq
    have mem := (Submodule.Quotient.mk_eq_zero S).mp eq
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
    change f a * 1 = s at ha
    exact outside ⟨a,by simpa using ha⟩
  have ex : ∃ p : Module.Dual K (L ⧸ S), p (S.mkQ s) ≠ 0 := by
    by_contra! h
    exact ne ((Module.forall_dual_apply_eq_zero_iff K _).mp h)
  obtain ⟨p,hp⟩ := ex
  let g := (p (S.mkQ s))⁻¹ • p.comp S.mkQ
  refine ⟨g.toAddMonoidHom,fun a x => g.map_smul a x,?_,?_⟩
  · have e : S.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
      (Submodule.subset_span (Set.mem_singleton _))
    change g 1 = 0
    simp [g,e]
  change g s = 1
  exact inv_mul_cancel₀ hp

variable {n : ℕ} {A : Family (Edge (n+1))} {U T : Finset (Fin (n+1))}
  {b k l : Fin (n+1)} {s : FieldAt (n+1)}

theorem project (off : incl A (oldPairs b)) (p : FieldAt (n+1) →+ FieldAt n)
    (lin : ∀ a x, p (renameField b a * x) = a * p x)
    (w : pinsAt U T A) :
    (fun i => renameField b (p (w.val i))) ∈ pinsAt U T A := by
  obtain ⟨pin,edge⟩ := pinned_iff.mp w.property
  apply pinned_iff.mpr
  refine ⟨fun i hi j => ?_,fun e he => ?_⟩
  · simp [pin i hi j]
  choose a ha using old_bar b (away.mp (off e he))
  have eq : ∑ j, a j * p (w.val j) = 0 := by
    have h := congrArg p (edge e he)
    simp only [dotProduct,map_sum,map_zero] at h
    simp only [← ha,lin] at h
    exact h
  simp only [dotProduct,← ha,← map_mul,← map_sum,eq,map_zero]

theorem split (off : incl A (oldPairs b)) (new : s ∉ Set.range (renameField b))
    (y : Fin 3 → FieldAt (n+1)) (old : ∀ j, y j ∈ Set.range (renameField b))
    (w : pinsAt U T A) (wk : ∀ j, w.val (k,j) = s * y j)
    (wl : ∀ j, w.val (l,j) = y j) :
    (∃ u : pinsAt U T A, (∀ j, u.val (k,j) = y j) ∧ ∀ j, u.val (l,j) = 0) ∧
    (∃ u : pinsAt U T A, (∀ j, u.val (k,j) = 0) ∧ ∀ j, u.val (l,j) = y j) := by
  obtain ⟨p,lin,z,o⟩ := extract _ s new
  let u : pinsAt U T A := ⟨_, project off p lin w⟩
  have uk (j) : u.val (k,j) = y j := by
    obtain ⟨a,ha⟩ := old j
    change renameField b (p (w.val (k,j))) = _
    rw [wk,← ha,mul_comm,lin,o,mul_one]
  have ul (j) : u.val (l,j) = 0 := by
    obtain ⟨a,ha⟩ := old j
    change renameField b (p (w.val (l,j))) = _
    rw [wl,← ha]
    have eq := lin a 1
    rw [mul_one,z,mul_zero] at eq
    rw [eq,map_zero]
  refine ⟨⟨u,uk,ul⟩,w - s • u,fun j => ?_,fun j => ?_⟩
  · change w.val (k,j) - s * u.val (k,j) = _
    rw [wk,uk,sub_self]
  change w.val (l,j) - s * u.val (l,j) = _
  rw [wl,ul,mul_zero,sub_zero]

end Graver.Several

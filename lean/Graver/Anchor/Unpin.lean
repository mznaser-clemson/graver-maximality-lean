import Graver.Anchor.Tests
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Twin
open scoped Classical
variable {n : ℕ} {A B : Family (Edge n)} {k l z b : Fin n} {T : Finset (Fin n)}
  {s : FieldAt n}

theorem gap_rate (w : Loads n) :
    gap k l z s w = 0 ↔ pairRate k z (functional n w) = s * pairRate l z (functional n w) := by
  rw [Several.test_pair,Several.test_pair,gap_eq]

set_option maxHeartbeats 700000 in
theorem unpin (size : 3 ≤ T.card) (cl : incl (onSet T) A) (kz : k ≠ z) (lz : l ≠ z)
    (zero : Kills (Full A T) (gap k l z s))
    {u : Velocity n} (hu : u ∈ velocities A) (nz : pairRate k z u = 1)
    (ok : pairRate k z u = s * pairRate l z u) :
    ∀ v ∈ velocities A, pairRate k z v = s * pairRate l z v := by
  obtain ⟨e,ke,ze⟩ := edge_pair kz
  obtain ⟨f,lf,zf⟩ := edge_pair lz
  have inc : incl A (Spokes.add A f) := fun _ h => .inl h
  have spans : (spatial n).spans (Spokes.add A f) e := by
    apply pin_spans size (fun g m => .inl (cl g m))
    intro w hw
    have mem : w ∈ Full A T :=
      full_iff.mpr ⟨vel_anti inc (full_iff.mp hw).1,(full_iff.mp hw).2⟩
    rw [← test_eval w kz ke ze,gap_eq.mp (zero w mem),test_eval w lz lf zf,
      (pinned_iff.mp hw).2 f (.inr rfl),mul_zero]
  rw [edge_rate kz ke ze] at nz
  rw [edge_rate kz ke ze,edge_rate lz lf zf,nz] at ok
  intro v hv
  let y := v - (s * v (loadRow f)) • u
  have hy : y ∈ velocities (Spokes.add A f) := by
    have onA : y ∈ velocities A := (velocities A).sub_mem hv ((velocities A).smul_mem _ hu)
    apply (vel_iff _ _).mpr
    rintro g (m|m)
    · exact (vel_iff _ _).mp onA g m
    subst g
    change (v - (s * v (loadRow f)) • u) _ = _
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linear_combination v (loadRow f) * ok
  have test := (Submodule.mem_dualAnnihilator _).mp hy _
    ((Isolated.spans_iff (Zero.row false) _ _).mp spans)
  change (v - (s * v (loadRow f)) • u) (loadRow e) = 0 at test
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,nz,mul_one] at test
  rw [edge_rate kz ke ze,edge_rate lz lf zf]
  exact sub_eq_zero.mp test

end Graver.Anchor

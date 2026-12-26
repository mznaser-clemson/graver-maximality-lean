import Graver.Bridge.Triangle

/-! Passing from two representatives to every motion. -/
noncomputable section
namespace Graver.Bridge
open Spokes Complete Spatial Spatial.Frame Generic Submodule
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

theorem Chart.residual (q : Chart B v) (u : Velocity n)
    (hu : u ∈ velocities (without B v)) :
    u - q.motion (u (loadRow q.e),u (loadRow q.f)) ∈ velocities (oldPairs v) := by
  let z := u - q.motion (u (loadRow q.e),u (loadRow q.f))
  have old : z ∈ velocities (without B v) := by
    exact sub_mem hu (add_mem (Submodule.smul_mem _ _ q.hx) (Submodule.smul_mem _ _ q.hy))
  have bound : bars (oldPairs v) ≤ LinearMap.ker z := by
    rw [← q.full]
    apply span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    rcases hg with (hg|hg)|hg
    · exact (mem_dualAnnihilator _).mp old _ (subset_span ⟨g,hg,rfl⟩)
    · subst g
      change z (loadRow q.e) = 0
      simp [z,motion,q.xe,q.ye]
    · subst g
      change z (loadRow q.f) = 0
      simp [z,motion,q.xf,q.yf]
  exact (mem_dualAnnihilator _).mpr (fun _ m => bound m)

theorem zero_pairs (z : Velocity n) (hz : z ∈ velocities (oldPairs v))
    (i j : Label B v) : pairRate i.val j.val z = 0 := by
  have aux (a b : Label B v) (lt : a.val < b.val) : pairRate a.val b.val z = 0 := by
    let e : Edge n := ⟨(a.val,b.val),lt⟩
    have he : oldPairs v e := pair_old (B:=B) (e:=e) ⟨a.property,b.property⟩
    exact (pair_value e z).trans ((mem_dualAnnihilator _).mp hz _ (subset_span ⟨e,he,rfl⟩))
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact aux i j h
  · simp [pairRate,h]
  · rw [exchange]; exact aux j i h

theorem trivial_affine (p : Frame (Label B v) (FieldAt n) (Aug n))
    (hp : ∀ i, p.P i = P i.val) (z : Velocity n) (hz : z ∈ velocities (oldPairs v)) :
    ∃ T : Rate (FieldAt n) (Aug n) →ₗ[FieldAt n] Aug n,
      ∀ i : Label B v, T (P i.val) = augment i.val z := by
  let vel := fun i : Label B v =>
    (LinearMap.id : FieldAt n →ₗ[FieldAt n] FieldAt n).smulRight (augment i.val z)
  let R : Label B v → Label B v → Rate (FieldAt n) (FieldAt n) := fun _ _ => 0
  have rep : p.Represents R vel := by
    intro i j m
    rw [hp,hp]
    simp only [vel,LinearMap.smulRight_apply,LinearMap.id_apply,map_smul,← smul_add]
    have eq : P i.val (augment j.val z) + P j.val (augment i.val z) = 0 := by
      rw [P_apply,P_apply]
      exact (mixed i.val j.val z).trans (by rw [zero_pairs z hz i j,neg_zero])
    rw [eq,smul_zero]
    rfl
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Label B v) by rw [p.size]; decide)
  obtain ⟨T,hT⟩ := p.interpolate R vel rep k (by simp [derivative,R]) 1
  refine ⟨T,fun i => ?_⟩
  rw [← hp,hT]
  simp [vel]

theorem all_affine (h : FirstFailure n) (w : Witness B)
    (low : valence B v = 5) (a : ¬ HasPivot B v) (u : Velocity n)
    (hu : u ∈ velocities (without B v)) :
    ∃ T : Rate (FieldAt n) (Aug n) →ₗ[FieldAt n] Aug n,
      ∀ i : Label B v, T (P i.val) = augment i.val u := by
  obtain ⟨q,⟨_,aff⟩|⟨piv,_⟩⟩ := five_neighbor_classification h w low
  · let m := (u (loadRow q.e),u (loadRow q.f))
    obtain ⟨T,hT⟩ := aff m
    have ex : ∃ p : Frame (Label B v) (FieldAt n) (Aug n), ∀ i, p.P i = P i.val := by
      cases n with
      | zero => exact Fin.elim0 v
      | succ n =>
        obtain ⟨p,_,_,hp,_⟩ := Generic.data low
        exact ⟨p,hp⟩
    obtain ⟨p,hp⟩ := ex
    obtain ⟨U,hU⟩ := trivial_affine p hp _ (q.residual u hu)
    refine ⟨U+T,fun i => ?_⟩
    rw [LinearMap.add_apply,hU,hT,map_sub]
    exact sub_add_cancel _ _
  · exact (a piv).elim

theorem detects_flex (h : FirstFailure n) (w : Witness B) (low : valence B v = 5)
    (u : Velocity n) (hu : u ∈ velocities B) (nu : u ∉ velocities (allEdges (Edge n)))
    (e : Edge n) (miss : ¬ (spatial n).spans B e) : u (loadRow e) ≠ 0 := by
  intro he
  apply nu
  have hi := (spatial n).self_le B e
  have total : spatial n B + 1 = spatial n (allEdges (Edge n)) := by
    rw [stress_line h w low,w.full]
    have a := spatial_full (n:=n) (by have := first_large h; omega)
    have b := cofactor_full (n:=n) (by have := first_large h; omega)
    omega
  have eq : bars (add B e) = bars (allEdges (Edge n)) := by
    have sub : incl (add B e) (allEdges (Edge n)) := fun _ _ => trivial
    apply Submodule.eq_of_le_of_finrank_eq (rows_mono _ sub)
    change spatial n (add B e) = spatial n (allEdges (Edge n))
    have := (spatial n).mono sub
    unfold Spokes.Rank.spans at miss
    omega
  have bound : bars (add B e) ≤ LinearMap.ker u := by
    apply span_le.mpr
    rintro _ ⟨g,(hg|rfl),rfl⟩
    · exact (mem_dualAnnihilator _).mp hu _ (subset_span ⟨g,hg,rfl⟩)
    · exact he
  rw [eq] at bound
  exact (mem_dualAnnihilator _).mpr (fun _ hx => bound hx)
end Graver.Bridge


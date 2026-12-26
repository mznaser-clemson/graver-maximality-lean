import Graver.Low
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Velocities are linear functionals on the block load space. Use the
quotient by all velocities killing the complete graph on the retained
labels. This also removes the unused three components at the deletion. -/
namespace Graver
open Spokes Submodule Module Complete
noncomputable section
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

abbrev Loads (n : ℕ) := Slot n → FieldAt n
abbrev Velocity (n : ℕ) := Dual (FieldAt n) (Loads n)
abbrev bars (E : Family (Edge n)) := rows (FieldAt n) (Zero.row false) E
abbrev velocities (E : Family (Edge n)) := (bars E).dualAnnihilator
abbrev trivialOn (E T : Family (Edge n)) :=
  (velocities T).comap (velocities E).subtype
abbrev modOut {K V : Type} [Field K] [AddCommGroup V] [Module K V] (p : Submodule K V) := V ⧸ p
abbrev Motions (E T : Family (Edge n)) := modOut (K := FieldAt n) (V := ↥(velocities E)) (trivialOn E T)

theorem dimension {E T : Family (Edge n)} (sub : incl E T) :
    finrank (FieldAt n) (Motions E T) + spatial n E = spatial n T := by
  have h : bars E ≤ bars T := rows_mono _ sub
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (bars E)
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (bars T)
  have c := Submodule.finrank_quotient_add_finrank (R:=FieldAt n) (M:=↥(velocities E)) (trivialOn E T)
  have d : finrank (FieldAt n) (trivialOn E T) = finrank (FieldAt n) (velocities T) :=
    (Submodule.comapSubtypeEquivOfLe (dualAnnihilator_anti h)).finrank_eq
  change finrank (FieldAt n) (Motions E T) + finrank (FieldAt n) (trivialOn E T) =
    finrank (FieldAt n) (velocities E) at c
  change spatial n E + finrank (FieldAt n) (velocities E) = _ at a
  change spatial n T + finrank (FieldAt n) (velocities T) = _ at b
  omega

open scoped Classical
def oldPairs (v : Fin n) := onSet (Finset.univ.erase v)

theorem away {e : Edge n} : oldPairs v e ↔ ¬ touches e v := by
  simp [oldPairs,onSet,touches]

theorem oldRank (h : FirstFailure n) (v : Fin n) :
    spatial n (oldPairs v) + 3 = spatial n (allEdges (Edge n)) := by
  have large := first_large h
  have a := spatial_full (n:=n) (by omega)
  have b := Complete.formula (spatial_rules n) (Finset.univ.erase v)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
    if_neg (by omega)] at b
  unfold oldPairs
  omega

theorem motion_line (h : FirstFailure n) (w : Witness B) (low : valence B v = 5) :
    finrank (FieldAt n) (Motions B (allEdges (Edge n))) = 1 := by
  have a := dimension (show incl B (allEdges (Edge n)) from fun _ _ => trivial)
  have b := stress_line h w low
  have c := spatial_full (n:=n) (by have := first_large h; omega)
  have d := cofactor_full (n:=n) (by have := first_large h; omega)
  rw [w.full] at b
  omega

theorem motion_plane (h : FirstFailure n) (w : Witness B) (low : valence B v = 5) :
    finrank (FieldAt n) (Motions (without B v) (oldPairs v)) = 2 := by
  have a := dimension (show incl (without B v) (oldPairs v) from fun _ g => away.mpr g.2)
  have b := deletion_rank h w v
  have c := spatial_full (n:=n) (by have := first_large h; omega)
  have d := cofactor_full (n:=n) (by have := first_large h; omega)
  have e := oldRank h v
  rw [w.full] at b
  omega

theorem neighbor_full (h : FirstFailure n) (w : Witness B) (low : valence B v = 5) :
    bars (filled B v) = bars (oldPairs v) := by
  have sub : incl (filled B v) (oldPairs v) := by
    rintro e (he|he)
    · exact away.mpr he.2
    · exact away.mpr (fun ht => off_neighbors (inside he ht))
  apply Submodule.eq_of_le_of_finrank_eq (rows_mono _ sub)
  change spatial n (filled B v) = spatial n (oldPairs v)
  have a := dimension (show incl (without B v) (oldPairs v) from fun _ g => away.mpr g.2)
  rw [motion_plane h w low] at a
  rw [neighbor_gain h w low,← a,add_comm]

theorem detected (h : FirstFailure n) (w : Witness B) (low : valence B v = 5)
    (u : Velocity n) (hu : u ∈ velocities (without B v)) (nu : u ∉ velocities (oldPairs v)) :
    ∃ e, onSet (neighbors B v) e ∧ u (Zero.row false e) ≠ 0 := by
  by_contra! kill
  apply nu
  unfold velocities
  rw [← neighbor_full h w low]
  apply (mem_dualAnnihilator _).mpr
  have bound : bars (filled B v) ≤ LinearMap.ker u := by
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    rcases he with old | pair
    · exact (mem_dualAnnihilator u).mp hu _ (subset_span ⟨e,old,rfl⟩)
    · exact kill e pair
  exact fun _ hx => bound hx

private theorem choose_two {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (D T : Submodule K V)
    (dim : 2 + finrank K T = finrank K D) (rate : I → V →ₗ[K] K)
    (detect : ∀ u : V, u ∈ D → u ∉ T → ∃ i, rate i u ≠ 0) :
    ∃ (u z : V) (e f : I), u ∈ D ∧ z ∈ D ∧ rate e u * rate f z ≠ rate e z * rate f u := by
  have out : ∃ u ∈ D, u ∉ T := by
    by_contra! sub
    have := Submodule.finrank_mono (show D ≤ T from fun {_} h => sub _ h)
    omega
  obtain ⟨u,hu,nu⟩ := out
  obtain ⟨e,ne⟩ := detect u hu nu
  let g := (rate e).domRestrict D
  have bound := (LinearMap.range g).finrank_le
  rw [Module.finrank_self] at bound
  have total := g.finrank_range_add_finrank_ker
  have large : ¬ LinearMap.ker g ≤ T.comap D.subtype := by
    intro hj
    have a := Submodule.finrank_mono hj
    have b : finrank K (T.comap D.subtype) ≤ finrank K T := by
      have h : T.comap D.subtype = (T ⊓ D).comap D.subtype := by
        ext v
        exact ⟨fun m => ⟨m,v.property⟩,fun h => h.1⟩
      rw [h, (Submodule.comapSubtypeEquivOfLe (inf_le_right : T ⊓ D ≤ D)).finrank_eq]
      exact Submodule.finrank_mono inf_le_left
    omega
  obtain ⟨z,hz,hout⟩ := Set.not_subset.mp (show ¬ (LinearMap.ker g : Set D) ⊆ (T.comap D.subtype : Set D) from large)
  obtain ⟨f,nf⟩ := detect z.val z.property hout
  refine ⟨u,z.val,e,f,hu,z.property,?_⟩
  change rate e z.val = 0 at hz
  rw [hz,zero_mul]
  exact mul_ne_zero ne nf

theorem independent_rates (h : FirstFailure n) (w : Witness B) (low : valence B v = 5) :
    ∃ (u z : Velocity n) (e f : Edge n),
      u ∈ velocities (without B v) ∧ z ∈ velocities (without B v) ∧
      onSet (neighbors B v) e ∧ onSet (neighbors B v) f ∧
      u (Zero.row false e) * z (Zero.row false f) ≠
      z (Zero.row false e) * u (Zero.row false f) := by
  let I := {e : Edge n // onSet (neighbors B v) e}
  let rate : I → Velocity n →ₗ[FieldAt n] FieldAt n := fun e =>
    { toFun := fun z => z (Zero.row false e.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have det : ∀ u ∈ velocities (without B v), u ∉ velocities (oldPairs v) →
      ∃ e, rate e u ≠ 0 := by
    intro u hu nu
    obtain ⟨e,he,ne⟩ := detected h w low u hu nu
    exact ⟨⟨e,he⟩,ne⟩
  have d : 2 + finrank (FieldAt n) (velocities (oldPairs v)) =
      finrank (FieldAt n) (velocities (without B v)) := by
    have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (bars (without B v))
    have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (bars (oldPairs v))
    have c := dimension (show incl (without B v) (oldPairs v) from fun _ g => away.mpr g.2)
    rw [motion_plane h w low] at c
    change spatial n (without B v) + finrank (FieldAt n) (velocities (without B v)) = _ at a
    change spatial n (oldPairs v) + finrank (FieldAt n) (velocities (oldPairs v)) = _ at b
    omega
  obtain ⟨u,z,e,f,hu,hz,ne⟩ := choose_two _ _ d rate det
  exact ⟨u,z,e.val,f.val,hu,hz,e.property,f.property,ne⟩
end
end Graver


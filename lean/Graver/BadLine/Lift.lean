import Graver.BadLine.Axes

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

/-- Each position, even a collapsed one, has full apex projection. -/
theorem kernel_bound (A : Extra v) (l : Fin n) (D : Fan G v) :
    Module.finrank (FieldAt n) (A.placed G (pos l) ⊓ LinearMap.ker (project v) :
      Submodule (FieldAt n) (Slot n → FieldAt n)) + 3 ≤
      Module.finrank (FieldAt n) (A.placed G (pos l)) := by
  let P := A.placed G (pos l)
  let L := (project v).domRestrict P
  have h : P ⊓ LinearMap.ker (project v) ≤ (LinearMap.ker L).map P.subtype := by
    unfold L
    rw [LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype]
  have b := (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
  have t := L.finrank_range_add_finrank_ker
  have eq : LinearMap.range L = ⊤ := axes A l D
  rw [eq,finrank_top,Module.finrank_pi,Fintype.card_fin] at t
  exact (Nat.add_le_add_right b 3).trans (by rw [add_comm,t])

theorem excludes (D : Fan G v) (p : pair G A e f) (l : Fin n)
    (low : Module.finrank (FieldAt n) (A.placed G (pos l)) ≤ A.rank (without G v) + 4)
    (a : row true e ∈ A.placed G (pos l)) (b : row true f ∈ A.placed G (pos l)) : False := by
  have le : A.system (add (add (without G v) e) f) ≤
      A.placed G (pos l) ⊓ LinearMap.ker (project v) := by
    rw [A.add_sys,A.add_sys]
    refine sup_le (sup_le (le_inf (old_le _ _ _) (off_old _ _)) ?_) ?_
    · exact span_le.mpr (Set.singleton_subset_iff.mpr ⟨a,block_off true
        (fun t => off_neighbors (inside p.1 t))⟩)
    exact span_le.mpr (Set.singleton_subset_iff.mpr ⟨b,block_off true
      (fun t => off_neighbors (inside p.2.1 t))⟩)
  have h := ((Nat.add_le_add_right (Submodule.finrank_mono le) 3).trans
    (kernel_bound A l D)).trans low
  have t := p.2.2
  unfold Extra.two Extra.rank at t
  unfold Extra.rank at h
  omega

theorem cheap (S : Scene G A) (p : pair G A e f) (u : touches e l) (w : touches f l) :
    Module.finrank (FieldAt n) (A.placed G (pos l)) ≤ A.rank (without G v) + 3 := by
  by_contra! bad
  have gain (g) (a : onSet (neighbors G v) g) (b : touches g l) :
      Module.finrank (FieldAt n) (A.placed G (pos l)) ≤ A.rank (without G v) + 4 ∧
      row true g ∈ A.placed G (pos l) := by
    have sub : A.placed G (pos l) ≤ A.placed (add G g) (pos l) :=
      sup_le_sup_left (rows_mono _ (fun _ h => .inl h)) _
    have hi := (limit A a b).trans S.low
    have h := Submodule.finrank_mono sub
    have eq := Submodule.eq_of_le_of_finrank_eq sub (by omega)
    refine ⟨h.trans hi,?_⟩
    rw [eq]
    exact mem_sup_right (Crossing.preserve _ (show without (add G g) v g from
      ⟨.inr rfl,fun h => off_neighbors (inside a h)⟩))
  exact excludes S.fan p l (gain e p.1 u).1 (gain e p.1 u).2 (gain f p.2.1 w).2

theorem extend (S : Scene G A) (p : pair G A e f) (u : touches e l) (w : touches f l)
    (Q : Dual n) (kill : ∀ x ∈ A.system (without G v), Q x = 0) :
    ∃ Q' : Dual n, (∀ x ∈ A.placed G (pos l), Q' x = 0) ∧
      ∀ x, project v x = 0 → Q' x = Q x := by
  let P := A.placed G (pos l)
  let L := (project v).domRestrict P
  have le : A.system (without G v) ≤ P ⊓ LinearMap.ker (project v) :=
    le_inf (old_le _ _ _) (off_old _ _)
  have upper := (kernel_bound A l S.fan).trans (cheap S p u w)
  have eq : A.system (without G v) = P ⊓ LinearMap.ker (project v) :=
    Submodule.eq_of_le_of_finrank_eq le (le_antisymm (Submodule.finrank_mono le)
      (Nat.le_of_add_le_add_right upper))
  obtain ⟨R,hR⟩ := L.exists_rightInverse_of_surjective (axes A l S.fan)
  let B := P.subtype.comp (R.comp (project v))
  refine ⟨Q - Q.comp B,?_,?_⟩
  · intro x hx
    have b : B x ∈ P := (R (project v x)).property
    have z : project v (B x) = project v x := LinearMap.congr_fun hR _
    have y : x - B x ∈ A.system (without G v) := by
      rw [eq]
      exact ⟨P.sub_mem hx b,LinearMap.mem_ker.mpr (by rw [map_sub,z,sub_self])⟩
    rw [LinearMap.sub_apply,LinearMap.comp_apply,← map_sub]
    exact kill _ y
  intro x hx
  simp [B,hx]

end Graver.BadLine

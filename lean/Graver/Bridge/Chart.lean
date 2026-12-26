import Graver.Motions

/-! Two neighbor pairs as coordinates. These calculations use the actual
spatial rows. A functional separating the first pair extends to the full
graph by the simultaneous deletion theorem. -/
noncomputable section
namespace Graver.Bridge
open Spokes Complete Submodule Module
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

abbrev loadRow (e : Edge n) := Zero.row false e

theorem separate {A : Family (Edge n)} {e : Edge n} (h : ¬ (spatial n).spans A e) :
    ∃ u ∈ velocities A, u (loadRow e) = 1 := by
  have ne : loadRow e ∉ bars A := fun m => h ((Isolated.spans_iff (Zero.row false) A e).mpr m)
  have ex : ∃ u ∈ velocities A, u (loadRow e) ≠ 0 := by
    by_contra! kill
    apply ne
    have mem := (mem_dualCoannihilator (Φ := velocities A) (loadRow e)).mpr kill
    unfold velocities at mem
    rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at mem
  obtain ⟨u,hu,hn⟩ := ex
  exact ⟨(u (loadRow e))⁻¹ • u, (velocities A).smul_mem _ hu,
    by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hn]⟩

theorem retained_one (w : Witness B) (low : valence B v = 5)
    {e : Edge n} (he : oldPairs v e) :
    (spatial n).spans B e ↔ (spatial n).spans (without B v) e := by
  let S : Family (Fin n) := fun i => i = v
  have a : ∀ i, S i → valence B i = 5 := by intro i hi; rw [show i = v from hi]; exact low
  have r : retained touches S e := by intro i hi; rw [show i = v from hi]; exact away.mp he
  have eq : meet B (retained touches S) = without B v := by
    funext x
    simp only [S,meet,retained,without,removeVertex,forall_eq]
  rw [← eq]
  exact w.deletion S a e r

theorem pair_old {e : Edge n} (he : onSet (neighbors B v) e) : oldPairs v e :=
  away.mpr (fun hv => off_neighbors (inside he hv))

structure Chart (B : Family (Edge n)) (v : Fin n) where
  e : Edge n
  f : Edge n
  he : onSet (neighbors B v) e
  hf : onSet (neighbors B v) f
  full : bars (add (add (without B v) e) f) = bars (oldPairs v)
  X : Velocity n
  Y : Velocity n
  hx : X ∈ velocities (without B v)
  hy : Y ∈ velocities (without B v)
  xe : X (loadRow e) = 1
  xf : X (loadRow f) = 0
  ye : Y (loadRow e) = 0
  yf : Y (loadRow f) = 1
  t : FieldAt n
  extendsBars : X + t • Y ∈ velocities B

theorem buildChart (h : FirstFailure n) (w : Witness B) (low : valence B v = 5) :
    Nonempty (Chart B v) := by
  let D := without B v
  let F := filled B v
  let r := spatial n
  have gain : r F = r D + 2 := neighbor_gain h w low
  obtain ⟨e,mem,he⟩ := r.augment (listing n) (by simp [listing]) (show r D < r F by omega)
  have en : ¬ r.spans D e := by unfold Spokes.Rank.spans; omega
  have ep : onSet (neighbors B v) e := mem.resolve_left (fun m => en (r.spans_of_mem m))
  obtain ⟨f,mf,hf⟩ := r.augment (listing n) (by simp [listing]) (show r (add D e) < r F by omega)
  have fn : ¬ r.spans (add D e) f := by unfold Spokes.Rank.spans; omega
  have fp : onSet (neighbors B v) f := mf.resolve_left (fun m => fn (r.spans_of_mem (.inl m)))
  have inclF : incl (add (add D e) f) F := by
    rintro _ ((hx|rfl)|rfl)
    · exact .inl hx
    · exact mem
    · exact mf
  have full : bars (add (add D e) f) = bars (oldPairs v) := by
    rw [← neighbor_full h w low]
    apply Submodule.eq_of_le_of_finrank_eq (rows_mono _ inclF)
    change r (add (add D e) f) = r F
    omega
  obtain ⟨u,hu,ue⟩ := separate (A:=B) (e:=e) (fun m =>
    en ((retained_one w low (pair_old ep)).mp m))
  obtain ⟨y,hy,yf⟩ := separate fn
  have uy : y ∈ velocities D :=
    dualAnnihilator_anti (rows_mono _ (show incl D (add D e) from fun _ g => .inl g)) hy
  have uu : u ∈ velocities D :=
    dualAnnihilator_anti (rows_mono _ (show incl D B from fun _ g => g.1)) hu
  have ye : y (loadRow e) = 0 :=
    (mem_dualAnnihilator _).mp hy _ (subset_span ⟨e,.inr rfl,rfl⟩)
  let t := u (loadRow f)
  refine ⟨⟨e,f,ep,fp,full,u - t • y,y,(velocities D).sub_mem uu
    ((velocities D).smul_mem t uy),uy,?_,?_,ye,yf,t,?_⟩⟩
  · simp [ue,ye]
  · simp [yf,t]
  · rwa [sub_add_cancel]

end Graver.Bridge


import Graver.Star.Clique

/-! # Two surviving rate identities force common triangle pins -/
noncomputable section
namespace Graver.Star
open Spokes Complete Finset Bridge Distribution Comparison Twin
open scoped Classical
set_option maxHeartbeats 600000

variable {n : ℕ} {H : Family (Graver.Edge n)} {k z a l : Fin n} {e : Graver.Edge n}

theorem get_edge (kz : k ≠ z) : ∃ e : Graver.Edge n, touches e k ∧ touches e z := by
  rcases lt_or_gt_of_ne kz with h|h
  · exact ⟨⟨(k,z),h⟩,.inl rfl,.inr rfl⟩
  exact ⟨⟨(z,k),h⟩,.inr rfl,.inl rfl⟩

theorem edge_rate (kz : k ≠ z) (tk : touches e k) (tz : touches e z) (u : Velocity n) :
    pairRate k z u = u (loadRow e) := by
  rw [← pair_value]
  rcases tk with b|b <;> rcases tz with t|t
  · exact (kz (b.symm.trans t)).elim
  · rw [b,t]
  · rw [b,t,exchange]
  exact (kz (b.symm.trans t)).elim

theorem spoke_rate (hz : z ∈ neighbors H k) {u : Velocity n} (hu : u ∈ velocities H) :
    pairRate k z u = 0 := by
  obtain ⟨ne,e,he,tk,tz⟩ := (One.graph_adj _ _ _).mp hz
  exact (edge_rate ne tk tz u).trans ((vel_iff _ _).mp hu e he)

theorem off_neighbor (off : incl H (oldPairs a)) : a ∉ neighbors H k := by
  intro h
  obtain ⟨_,e,he,_,t⟩ := (One.graph_adj _ _ _).mp h
  exact away.mp (off _ he) t

theorem conditional_clique (ext : XandV) (h : FirstFailure n)
    (off : incl H (oldPairs a)) (ak : a ≠ k) (al : a ≠ l) (az : a ≠ z)
    (kl : k ≠ l) (kz : k ≠ z) (lz : l ≠ z)
    (small : valence H k ≤ 4) (free : spatial n H = spatial n (without H k) + valence H k)
    {s : FieldAt n} (ns : s ≠ 0)
    (test : ∀ u ∈ velocities H, pairRate k z u = s * pairRate l z u)
    (moving : ∃ u ∈ velocities H, pairRate k z u = 1) :
    z ∉ neighbors H k ∧ ∃ T ⊆ neighbors H k, 3 ≤ T.card ∧
      ∀ u ∈ velocities H, pairRate k z u = 0 →
        ∀ i ∈ insert z T, ∀ j ∈ insert z T, pairRate i j u = 0 := by
  obtain ⟨u,hu,one⟩ := moving
  have out : z ∉ neighbors H k :=
    fun m => one_ne_zero (one.symm.trans (spoke_rate m hu))
  obtain ⟨f,fl,fz⟩ := get_edge lz
  obtain ⟨g,gk,gz⟩ := get_edge kz
  have fk : ¬ touches f k := by unfold touches at *; omega
  let A := add H f
  have avoid : incl (add A g) (oldPairs a) := by
    rintro _ ((m|rfl)|rfl)
    · exact off _ m
    · apply away.mpr; unfold touches at *; omega
    apply away.mpr; unfold touches at *; omega
  have important : ¬ (spatial n).spans H f := by
    intro sp
    have zero : u (loadRow f) = 0 := (Submodule.mem_dualAnnihilator _).mp hu _
      ((Isolated.spans_iff (Zero.row false) _ _).mp sp)
    exact one_ne_zero (one.symm.trans (by rw [test _ hu,edge_rate lz fl fz,zero,mul_zero]))
  have same : neighbors A k = neighbors H k := off_add fk
  have d : valence A k = valence H k := by rw [← card_neighbors,same,card_neighbors]
  have indep : spatial n A = spatial n (without A k) + valence A k := by
    have miss : ¬ (spatial n).spans (without H k) f :=
      fun sp => important ((spatial n).spans_mono (fun _ m => m.1) sp)
    unfold Spokes.Rank.spans at important miss
    unfold A
    rw [away_add fk,show valence (add H f) k = valence H k from d]
    have lo := (spatial n).self_le H f
    have lo' := (spatial n).self_le (without H k) f
    have hi := (spatial n).unit H f
    have hi' := (spatial n).unit (without H k) f
    omega
  have span : (spatial n).spans A g := by
    by_contra no
    obtain ⟨w,hw,value⟩ := separate no
    have keep : w ∈ velocities H := vel_anti (fun _ m => .inl m) hw
    have zero := (vel_iff _ _).mp hw f (.inr rfl)
    rw [← edge_rate kz gk gz,test _ keep,edge_rate lz fl fz,zero,mul_zero] at value
    exact zero_ne_one value
  obtain ⟨T,sub,big,all⟩ := extra_spoke ext h kz gk gz avoid (by rwa [same])
    (d.le.trans small) indep span
  rw [same] at sub
  refine ⟨out,T,sub,big,?_⟩
  intro w hw kill i hi j hj
  have keep : w ∈ velocities A := by
    apply (vel_iff _ _).mpr
    rintro r (m|rfl)
    · exact (vel_iff _ _).mp hw _ m
    rw [← edge_rate lz fl fz]
    exact (mul_eq_zero.mp ((test _ hw).symm.trans kill)).resolve_left ns
  by_cases eq : i = j
  · simp [eq,pairRate]
  obtain ⟨r,ri,rj⟩ := get_edge eq
  have mem : onSet (insert z T) r := by
    rcases ri with m|m <;> rcases rj with q|q
    · exact (eq (m.symm.trans q)).elim
    · exact ⟨m.symm ▸ hi,q.symm ▸ hj⟩
    · exact ⟨q.symm ▸ hj,m.symm ▸ hi⟩
    exact (eq (m.symm.trans q)).elim
  exact (edge_rate eq ri rj w).trans ((Submodule.mem_dualAnnihilator _).mp keep _
    ((Isolated.spans_iff (Zero.row false) _ _).mp (all _ mem)))

end Graver.Star

import Graver.Mover.Graph

/-! # The affine ratio at a low-loss pivot of the actual graph -/
noncomputable section
namespace Graver.Mover
open Matrix Module Submodule MvPolynomial Spokes Placement Bridge Isolated Complete Finset
open scoped Classical

variable {n : ℕ}
attribute [local instance] Graver.Midpoint.charZero

theorem difference_det (a : Option (Fin 3) → Fin n) (ha : Function.Injective a) :
    (Matrix.of fun r j => pos (a none) j - pos (a (some r)) j).det ≠ 0 := by
  let A := Matrix.of fun r j => pos (a none) j - pos (a (some r)) j
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  have ker (x : Triple (FieldAt n)) (hx : A *ᵥ x = 0) : x = 0 := by
    let y : Generic.V n := fun i => Option.elim i (-(∑ j, pos (a none) j * x j)) x
    have eval (i) : Generic.P (a i) y = 0 := by
      rw [Generic.P_apply]
      cases i with
      | none => simp [y]
      | some r =>
        have h := congrFun hx r
        simp [A,mulVec,dotProduct,sub_mul,sum_sub_distrib] at h
        simp [y,sub_eq_zero.mp h]
    obtain ⟨b,hb⟩ := Generic.fourBasis (by simp) a ha
    have all (f : Dual (FieldAt n) (Generic.V n)) : f y = 0 := by
      rw [← b.sum_repr f]
      simp [LinearMap.sum_apply,hb,eval]
    funext j
    exact all (LinearMap.proj (some j))
  intro x y h
  exact sub_eq_zero.mp (ker (x-y) (by rw [mulVec_sub,h,sub_self]))

theorem four_neighbors {W : Family (Edge n)} {k : Fin n}
    (loss : spatial n (without W k) + 4 ≤ spatial n W) :
    ∃ a : Option (Fin 3) → Fin n, Function.Injective a ∧ ∀ j, a j ∈ neighbors W k := by
  have deg := extend_size (spatial n) (without W k) (B:=W) (fun _ h => h.1)
  have size := partition W k
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin 3)) ≤ Fintype.card ↥(neighbors W k) by
      simp [card_neighbors]; omega)
  exact ⟨_,Subtype.val_injective.comp e.injective,fun j => (e j).property⟩

variable {A : Family (Edge (n+1))} {Y : Finset (Fin (n+1))}
    {i k l : Fin (n+1)} {s : FieldAt (n+1)}

theorem off (h : Site A Y i k l s) {r : Fin (n+1)} (hr : r ∈ neighbors A k) :
    r ∈ Stack.remain i k := by
  obtain ⟨ne,e,he,_,m⟩ := (One.graph_adj _ _ _).mp hr
  exact (Stack.rest_iff _).mpr ⟨fun hi => away.mp (h.old e he) (hi ▸ m),ne.symm⟩

theorem neighbor_rate {r : Fin (n+1)} (hr : r ∈ neighbors A k)
    {u : Velocity (n+1)} (hu : u ∈ velocities A) : pairRate k r u = 0 := by
  obtain ⟨ne,e,he,hk,hv⟩ := (One.graph_adj _ _ _).mp hr
  have eq := Stack.killEdge hu he
  rw [← pair_value] at eq
  rcases hk with hk|hk <;> rcases hv with hv|hv
  · exact (ne (hk.symm.trans hv)).elim
  · rwa [hk,hv] at eq
  · rw [exchange]; rwa [hk,hv] at eq
  · exact (ne (hk.symm.trans hv)).elim

theorem neighbor_positions (H : Site A Y i k l s)
    (a : Option (Fin 3) → Fin (n+1)) (ha : Function.Injective a)
    (inA : ∀ j, a j ∈ neighbors A k) :
    ∃ p : Option (Fin 3) → Triple (FieldAt n),
      (∀ v j, renameField k (p v j) = pos (a v) j - pos l j) ∧
      (Matrix.of (fun r j => p none j - p (some r) j)).det ≠ 0 := by
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq H.lk
  choose r hr using fun v => Fin.exists_succAbove_eq
    (((Stack.rest_iff _).mp (off H (inA v))).2)
  have inj : Function.Injective r := by
    intro v w e
    apply ha
    rw [← hr v,← hr w,e]
  refine ⟨fun v j => pos (r v) j - pos b j,?_,?_⟩
  · simp [rename_pos,hr,hb]
  · simpa only [sub_sub_sub_cancel_right] using difference_det r inj

theorem site_affine (H : Site A Y i k l s)
    (loss : spatial (n+1) A ≤ spatial (n+1) (without A k) + 5) :
    ∃ (β : FieldAt n) (ψ : Triple (FieldAt n)),
      s = renameField k β - ∑ j, renameField k (ψ j) * (pos k j - pos l j) := by
  obtain ⟨f,inj,base,fresh⟩ := relative k l H.lk
  have old : Old f (kept A Y i k) := old_kernel k (fun _ h => away.mpr h.2) base
  have bound : finrank (FieldAt (n+1)) ↥(kept A Y i k) ≤ 4 := by
    have := H.counts
    omega
  obtain ⟨u,b,_,_,_,_,split⟩ := coordinates inj old (site_plane H fresh) bound
  obtain ⟨a,ha,inc⟩ := four_neighbors (loss_four H)
  obtain ⟨p,hp,det⟩ := neighbor_positions H a ha inc
  let N : Neighbors (FieldAt n) :=
    ⟨p,fun v j r => u j (a v,r),fun v r => b (a v,r),det⟩
  have restores : N.Restores f s := by
    intro y hy
    simp only [fresh] at hy
    obtain ⟨w,hw,pin,mover,mate⟩ := H.covers y hy
    obtain ⟨w',hw',res⟩ := H.restrict hw pin
    obtain ⟨t,ht⟩ := split ⟨w',hw'⟩
    refine ⟨t,fun v => ?_⟩
    have eq (r) : N.velocity f v y t r = component w (a v) r := by
      have e := ht (a v,r)
      have mate' (j) : w' (l,j) = y j :=
        (res l ((Stack.rest_iff _).mpr ⟨H.li,H.lk⟩) j).trans (congrFun mate j)
      simp only [mate'] at e
      exact e.symm.trans (res (a v) (off H (inc v)) r)
    have h := neighbor_rate (inc v) hw
    unfold Neighbors.Bar
    simp only [eq,show N.p = p from rfl,base,hp,fresh,sub_sub_sub_cancel_right]
    simpa only [pairRate,mover,Pi.smul_apply,smul_eq_mul] using h
  obtain ⟨β,ψ,rep⟩ := N.affine f restores inj
  exact ⟨β,ψ,by simpa only [base,fresh] using rep⟩

end Graver.Mover

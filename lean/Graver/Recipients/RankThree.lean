import Graver.Recipients.Cross

/-! At rank three, no internal pair of either list is in the closure
of the cross edges. The resulting body counts give the degree bounds. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

variable {n : ℕ} {G F : Family (Edge n)} {i a b v : Fin n} {A B : Finset (Fin n)}
    {W : Type} [AddCommGroup W] [Module (FieldAt n) W] [FiniteDimensional (FieldAt n) W]
    {x : Col n} {Q : W →ₗ[FieldAt n] Form n} {M : B → W →ₗ[FieldAt n] DualCol n}
    {c : B → FieldAt n} {d : W →ₗ[FieldAt n] DualCol n}

omit [FiniteDimensional (FieldAt n) W] in
theorem active_except (four : A.card = 4) (rank : finrank (FieldAt n) (LinearMap.range d) = 3)
    (zero : ¬ Live d a) (ne : b ≠ a) : Live d b := by
  by_contra bad
  let S : Finset (Fin n) := {b,a}
  have cnt : S.card = 2 := card_pair ne
  let L := span (FieldAt n) (Set.range fun y : S => P y.val)
  have dim : finrank (FieldAt n) L = 2 := by
    unfold L
    rw [finrank_span_eq_card (independent_cols four S (by omega)),Fintype.card_coe,cnt]
  have inc : LinearMap.range d ≤ L.dualAnnihilator := by
    rintro _ ⟨w,rfl⟩
    apply (mem_dualAnnihilator _).mpr
    change L ≤ LinearMap.ker (d w)
    apply span_le.mpr
    rintro _ ⟨y,rfl⟩
    change d w (P y.val) = 0
    rcases mem_insert.mp y.property with eq|eq
    · rw [eq]
      exact by_contra (fun nz => bad ⟨w,nz⟩)
    · rw [mem_singleton.mp eq]
      exact by_contra (fun nz => zero ⟨w,nz⟩)
  have le := Submodule.finrank_mono inc
  have num := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [Module.finrank_eq_card_basis (axes n),show Fintype.card Axis = 4 by decide] at num
  rw [dim] at num
  rw [rank] at le
  exact (show ∀ t : ℕ, 3 ≤ t → 2+t = 4 → False by omega) _ le num

theorem sparse_three (h : FirstFailure n) (off : incl F (oldPairs i))
    (ia : i ∉ A) (ib : i ∉ B) (dis : Disjoint A B)
    (g : StackHyp A B x Q M) (eq : ∀ b, M b = c b • d)
    (model : CrossModel F A B Q c d) (rank : finrank (FieldAt n) (LinearMap.range d) = 3) :
    Sparse (expansion F A B) A ∧ Sparse (expansion F A B) B := by
  have dim := d.finrank_range_add_finrank_ker
  rw [rank,g.dim] at dim
  have nonzero : LinearMap.ker d ≠ ⊥ := by
    intro e
    have z : finrank (FieldAt n) (LinearMap.ker d) = 0 := by rw [e]; simp
    rw [z] at dim
    omega
  obtain ⟨w,m,nw⟩ := exists_mem_ne_zero_of_ne_bot nonzero
  have zw := LinearMap.mem_ker.mp m
  have z (b) : M b w = 0 := by rw [eq,LinearMap.smul_apply,zw,smul_zero]
  have nq : Q w ≠ 0 := fun bad => nw (g.joint w bad z)
  have nine : (A ∪ B).card = 9 := by rw [card_union_of_disjoint dis,g.four,g.five]
  have diag (j) (hj : j ∈ A ∪ B) : Q w (P j) (P j) = 0 := by
    rcases mem_union.mp hj with ha|hb
    · exact g.diag _ _ ha
    have e := g.extra w ⟨j,hb⟩
    rw [z,LinearMap.zero_apply,mul_zero] at e
    exact e
  have non {r s : Fin n} (hr : r ∈ A ∪ B) (hs : s ∈ A ∪ B) (rs : r ≠ s) :=
    nine_mixed nine (Q w) (g.sym w) nq diag hr hs rs
  obtain ⟨u,hu,r,ra,rb⟩ := model.realizes w
  have keep : u ∈ velocities (join F (crosses A B)) := by
    apply (vel_iff _ _).mpr
    rintro e (mem|⟨a,ha,b,hb,ne,s,t⟩)
    · exact killEdge hu mem
    have val : -pairRate a b u = _ := r a ha ⟨b,hb⟩
    rw [edge_rate ne s t,zw,LinearMap.zero_apply,mul_zero] at val
    exact neg_eq_zero.mp val
  have away' : incl (join F (crosses A B)) (oldPairs i) :=
    fun e m => m.elim (off e) (fun t => away.mpr (off_cross ia ib t))
  have kill (e) (m : expansion F A B e) (eold : oldPairs i e) : pairRate e.val.1 e.val.2 u = 0 :=
    (pair_value e u).trans ((compare_edge h away' eold).mp m u keep)
  constructor
  · intro e he he'
    have eq := kill e he' (away.mpr fun t => ia (inside he t))
    apply non (mem_union_left _ he.1) (mem_union_left _ he.2) e.property.ne
    rw [← ra _ he.1 _ he.2,eq,neg_zero]
  · intro e he he'
    have eq := kill e he' (away.mpr fun t => ib (inside he t))
    apply non (mem_union_right _ he.1) (mem_union_right _ he.2) e.property.ne
    rw [← rb zw _ he.1 _ he.2,eq]

end Graver.Recipients

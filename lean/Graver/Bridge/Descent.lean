import Graver.Bridge.Chart

/-! Descent of the two normalized rate lists. A normalized motion need
not itself have old-field coefficients. Its values on the old row
generators do, so all old pair rates do by descent of linear span. -/
noncomputable section
namespace Graver.Bridge
open Spokes Isolated Submodule
variable {n : ℕ}

section
variable {S K I J E : Type} [Field S] [Field K]

theorem descend_eval (φ : S →+* K) (τ : I → J)
    (u : E → I → S) (w : E → J → K)
    (inside : ∀ e i, w e (τ i) = φ (u e i))
    (outside : ∀ e j, j ∉ Set.range τ → w e j = 0)
    (A : Family E) (e : E) (mem : w e ∈ rows K w A)
    (L : (J → K) →ₗ[K] K) (vals : ∀ a, A a → L (w a) ∈ Set.range φ) :
    L (w e) ∈ Set.range φ := by
  have hs := (span_transfer φ τ u w inside outside A e).mpr mem
  have aux (x : I → S) (hx : x ∈ rows S u A) :
      ∃ y : J → K, L y ∈ Set.range φ ∧ (∀ i, y (τ i) = φ (x i)) ∧
        (∀ j, j ∉ Set.range τ → y j = 0) := by
    unfold rows at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨w a,vals a ha,inside a,outside a⟩
    | zero => exact ⟨0,⟨0,by simp⟩,by simp,by simp⟩
    | add x z _ _ ih ik =>
      obtain ⟨y,⟨a,ha⟩,iy,oy⟩ := ih
      obtain ⟨v,⟨b,hb⟩,iv,ov⟩ := ik
      exact ⟨y+v,⟨a+b,by rw [map_add,ha,hb,map_add]⟩,by simp [iy,iv],
        fun j hj => by simp [oy j hj,ov j hj]⟩
    | smul a x _ ih =>
      obtain ⟨y,⟨b,hb⟩,iy,oy⟩ := ih
      exact ⟨φ a • y,⟨a*b,by rw [map_mul,hb,map_smul,smul_eq_mul]⟩,
        by simp [iy],fun j hj => by simp [oy j hj]⟩
  obtain ⟨y,hy,iy,oy⟩ := aux _ hs
  have eq : w e = y := by
    funext j
    by_cases hj : j ∈ Set.range τ
    · obtain ⟨i,rfl⟩ := hj
      exact (inside e i).trans (iy i).symm
    · exact (outside e j hj).trans (oy j hj).symm
  rwa [eq]
end

variable {B : Family (Edge (n+1))} {v : Fin (n+1)}

theorem old_eval (v : Fin (n+1)) (A : Family (Edge (n+1))) (ha : incl A (oldPairs v))
    (L : Velocity (n+1)) (vals : ∀ a, A a → L (loadRow a) ∈ Set.range (renameField v))
    (e : Edge (n+1)) (he : oldPairs v e) (mem : loadRow e ∈ bars A) :
    L (loadRow e) ∈ Set.range (renameField v) := by
  obtain ⟨g,rfl⟩ := keep_covers v (away.mp he)
  have sub : bars A ≤ rows (FieldAt (n+1)) (loadRow ∘ keepEdge v) (A ∘ keepEdge v) := by
    apply span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨k,rfl⟩ := keep_covers v (away.mp (ha _ hf))
    exact subset_span ⟨k,hf,rfl⟩
  exact descend_eval (renameField v) (keepSlot v) loadRow (loadRow ∘ keepEdge v)
    (fun f j => bar_inside v f _ _ (rename_diff v f) j)
    (fun f j hj => bar_outside v f _ j hj) (A ∘ keepEdge v) g (sub mem) L
    (fun f hf => vals _ hf)

theorem Chart.descend (q : Chart B v) (g : Edge (n+1)) (hg : oldPairs v g) :
    q.X (loadRow g) ∈ Set.range (renameField v) ∧ q.Y (loadRow g) ∈ Set.range (renameField v) := by
  let A := add (add (without B v) q.e) q.f
  have old : incl A (oldPairs v) := by
    rintro _ ((ha|rfl)|rfl)
    · exact away.mpr ha.2
    · exact pair_old q.he
    · exact pair_old q.hf
  have mg : loadRow g ∈ bars A := by
    rw [show bars A = bars (oldPairs v) from q.full]
    exact subset_span ⟨g,hg,rfl⟩
  constructor
  · refine old_eval v A old _ ?_ g hg mg
    rintro a ((ha|rfl)|rfl)
    · exact ⟨0,(map_zero _).trans ((mem_dualAnnihilator _).mp q.hx _
        (subset_span ⟨a,ha,rfl⟩)).symm⟩
    · exact ⟨1,(map_one _).trans q.xe.symm⟩
    · exact ⟨0,(map_zero _).trans q.xf.symm⟩
  · refine old_eval v A old _ ?_ g hg mg
    rintro a ((ha|rfl)|rfl)
    · exact ⟨0,(map_zero _).trans ((mem_dualAnnihilator _).mp q.hy _
        (subset_span ⟨a,ha,rfl⟩)).symm⟩
    · exact ⟨0,(map_zero _).trans q.ye.symm⟩
    · exact ⟨1,(map_one _).trans q.yf.symm⟩
end Graver.Bridge


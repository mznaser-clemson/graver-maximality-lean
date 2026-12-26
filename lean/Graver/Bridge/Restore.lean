import Graver.Bridge.Flat

noncomputable section
namespace Graver.Deletion.Anchors
open Common Cross Coprime Matrix Module Spokes Complete Finset Filter Topology Submodule
open Graver.Placement Divisor

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

variable {n : ℕ} {X : Finset (Fin n)} {F B : Family (Edge n)}
  {v x : Fin n} {p : Slot n → ℝ}

variable (D : Anchors p v)
theorem ambient (inc : incl (without B x) F) (nbr : ∀ i, D.ids i ∈ neighbors B x)
    (interp : ∀ᶠ q in 𝓝 p, Interpolates B x q) :
    ∀ᶠ Q in 𝓝 (columnAt p), (∀ i, Last (Q i) = 1) →
      ∀ u : Fin n → Covector, (∀ k, u k (Q k) = 0) →
      (∀ a ∈ Base B F x, Stress.rate Q u (endpoints F a).1 (endpoints F a).2 = 0) →
      ∃ M : Vec →ₗ[ℝ] Covector, ∀ i, M (Q (D.ids i)) = u (D.ids i) := by
  filter_upwards [(dehom_cont p).eventually interp] with Q h
  intro last u hu he
  have eq := reconstruct Q last
  have zero (i) : u i (columnAt (dehom Q) i) = 0 := by rw [eq]; exact hu i
  obtain ⟨M,hm⟩ := physical_interpolation h u zero (by
    rw [eq]
    exact fun e he' => he ⟨e,inc e he'⟩ he')
  rw [eq] at hm
  exact ⟨M,fun i => hm _ (nbr i)⟩

def Lists (F : Family (Edge n)) : Prop :=
  ∃ bodies : Set (Set (Fin n)), Stress.splits ℝ (endpoints F) (columnAt p) bodies ∧
    ∀ t : Option (Fin 4) → ℝ, ∃ z ∈ Stress.lists (columnAt p) bodies, ∀ i, z (D.ids i) = t i

theorem restorable (gen : AlgebraicIndependent ℚ p) (h : FirstFailure n) (basis : Witness B)
    (low : valence B x = 5) (a : ¬ HasPivot B x) (flat : FlatAt B x F X v)
    (nbr : ∀ i, D.ids i ∈ neighbors B x) (L : D.Lists F)
    (interp : ∀ᶠ q in 𝓝 p, Interpolates B x q) :
    D.Restorable (univ.erase x) X F := by
  classical
  constructor
  · intro w hw
    have e : D.fieldOp w (columnAt p v) = vcol p v w :=
      D.extend_at flat nbr interp.self_of_nhds hw none
    have zero (k) : w (v,k) = 0 :=
      mem_pinnedKernel.mp hw ⟨.inl (v,k),.inr (mem_insert_self _ _)⟩
    rw [e]
    apply LinearMap.ext
    intro z
    simp [vcol,zero]
  intro w hw nw
  obtain ⟨b,old,det⟩ := flex gen h basis low
  obtain ⟨bodies,split,onto⟩ := L
  have noc := D.no_triangle a nbr det
  have last (i) : Last (columnAt p i) = 1 := rfl
  have trans := Stress.transport_near (endpoints F) (columnAt p) Last last split
    (field p b) D.ids (fun i j => D.rate w (columnAt p v) i j ≠ 0) (Base B F x)
    (fun i hi => old i.val (show without B x i.val from hi).1)
    (D.cover_flat gen flat nbr interp.self_of_nhds hw nw) onto (D.ambient flat.keep nbr interp)
  exact nonbipartite_columns (by simp) noc (by simp [Vec,Cross.Four]) trans

end Graver.Deletion.Anchors

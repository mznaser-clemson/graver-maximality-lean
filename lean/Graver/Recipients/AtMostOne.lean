import Graver.Recipients.PairRates
import Graver.Recipients.LinearList

/-! In the surjective case at most one internal pair is spanned by the
one-anchor expansion. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

open Isolated
variable {n : ℕ} {F : Family (Edge (n+1))} {i a : Fin (n+1)}
    {A B : Finset (Fin (n+1))}
    {W : Type} [AddCommGroup W] [Module (FieldAt (n+1)) W] [FiniteDimensional (FieldAt (n+1)) W]
    {Q : W →ₗ[FieldAt (n+1)] Form (n+1)}
    {x : Col (n+1)} {M : B → W →ₗ[FieldAt (n+1)] DualCol (n+1)}
    {c : B → FieldAt (n+1)} {d : W →ₗ[FieldAt (n+1)] DualCol (n+1)}

theorem at_most_one (h : FirstFailure (n+1)) (off : incl F (oldPairs i))
    (ia : i ∉ A) (ib : i ∉ B) (ha : a ∈ A) (dis : Disjoint A B)
    (g : StackHyp A B x Q M) (eq : ∀ b, M b = c b • d)
    (two : 2 ≤ (active c).card) (onto : Function.Surjective d)
    (rates : InternalRates F A B Q c d)
    (old : ∀ b : B, c b ∈ Set.range (renameField a))
    (e f : Edge (n+1)) (he : onSet B e) (hf : onSet B f)
    (se : expansion F {a} B e) (sf : expansion F {a} B f) : e = f := by
  by_contra bad
  let U := A.erase a ∪ B
  have au : U ⊆ A ∪ B := union_subset_union (erase_subset _ _) (Subset.refl _)
  have bu : B ⊆ U := subset_union_right
  have eight : U.card = 8 := by
    rw [show U = A.erase a ∪ B from rfl,
      card_union_of_disjoint (dis.mono_left (erase_subset _ _)),card_erase_of_mem ha,g.four,g.five]
  have away : a ∉ U := by simp [U,Finset.disjoint_left.mp dis ha]
  have old' (t) (_ : t ∈ U) : extendByZero c t ∈ Set.range (renameField a) := by
    by_cases m : t ∈ B
    · rw [extendByZero,dif_pos m]
      exact old _
    rw [extendByZero,dif_neg m]
    exact ⟨0,map_zero _⟩
  have eu : onSet U e := ⟨bu he.1,bu he.2⟩
  have fu : onSet U f := ⟨bu hf.1,bu hf.2⟩
  obtain ⟨b,hb,j,hj,bj⟩ := one_lt_card.mp two
  have act (b) (m : b ∈ active c) : extendByZero c b ≠ 0 := by
    rw [extendByZero,dif_pos (active_sub _ m)]
    exact (active_iff _ _).mp m
  suffices fit : ∃ L : DualCol (n+1), ∀ t ∈ U, L (P t) = extendByZero c t by
    obtain ⟨L,hL⟩ := fit
    apply g.no_form eq L
    intro y
    rw [hL _ (bu y.property),extendByZero,dif_pos y.property]
  apply test_list eight eu fu bad away old'
    ⟨b,bu (active_sub _ hb),j,bu (active_sub _ hj),bj,act _ hb,act _ hj⟩
  intro D z
  obtain ⟨w,rfl⟩ := onto D
  exact ⟨Q w,g.diag w _ ha,g.sym w,fun _ m => extra_rates g eq dis w _ (au m),
    pair_rates h off ia ib ha rates he se w z,pair_rates h off ia ib ha rates hf sf w z⟩

end Graver.Recipients

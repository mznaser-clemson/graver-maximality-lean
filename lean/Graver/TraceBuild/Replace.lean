import Graver.TraceBuild.Minimal
import Graver.TraceBuild.Finish
import Graver.Boundary.Local
/-! # Replace a minimal boundary by one of smaller filling cost -/
noncomputable section
namespace Graver.TraceBuild
open Spokes Complete Finset Module Submodule Comparison FlatProof Boundary
open scoped Classical
set_option maxHeartbeats 500000
variable {n : ℕ} {S T U : Finset (Fin n)} {v c u : Fin n}
    {G F : Family (Edge n)} {e : Edge n}

open CofactorFan hiding active

def Lines : Prop :=
  ∀ {n : ℕ} {G : Family (Edge n)} {v : Fin n} {A : Extra v}, Scene G A →
    ∃ c ∈ neighbors G v, ∃ p : Edge n → Poly n,
    ∃ q : (Slot n → FieldAt n) →ₗ[FieldAt n] FieldAt n,
    (∀ u ∉ insert v (neighbors G v), ∀ z e, MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n))
      (Crossing.draw u z) (p e) = algebraMap (Poly n) (FieldAt n) (p e)) ∧
    (∀ e, p e ≠ 0 ↔ onSet ((neighbors G v).erase c) e) ∧
    (∀ x ∈ A.system G, q x = 0) ∧
    (∀ e, onSet (insert v (neighbors G v)) e → q (Zero.row true e) =
      algebraMap (Poly n) (FieldAt n) (p e))

theorem switch (line : Lines) {A : Extra v} (s : Scene G A) {t : ℕ} (b : t ≤ 2)
    (small : price (insert v (neighbors G v)) G ≤ cofactor n G + t) :
    ∃ Q : Trace (insert v (neighbors G v)), ∃ F, Case Q F ∧
      active F ⊆ active G ∪ insert v (neighbors G v) ∧
      price (insert v (neighbors G v)) F ≤ cofactor n F + t ∧ Sound Q := by
  have five : (neighbors G v).card = 5 := by
    rw [← Fintype.card_coe,← Fintype.card_congr s.fan.label.toEquiv]
    rfl
  obtain ⟨c,hc,p,q,fixed,supp,zero,values⟩ := line s
  exact build five off_neighbors hc b small p q fixed supp
    (fun x hx => zero x (Submodule.mem_sup_right hx)) values

theorem replace (line : Lines) {P : Trace T} (c : Minimal P G) (m : v ∈ active G) (out : v ∉ T)
    {A : Extra v} (eq : P.test = A.rank) (d : valence G v ≤ 5)
    (small : Scene G A → price (insert v (neighbors G v)) G ≤ cofactor n (without G v) + 6) :
    False := by
  obtain ⟨s⟩ := local_scene c m out eq d
  obtain ⟨five,cost,_,_⟩ := last_case c m out eq d
  have gain := deletion_gain c.free v
  have bound := small s
  obtain ⟨Q,F,h,sub,cheap,ok⟩ := switch line s (t:=1) (by decide) (by omega)
  have all : insert v (neighbors G v) ⊆ active G := by
    apply insert_subset m
    intro w hw
    obtain ⟨_,e,g,_,touch⟩ := (One.graph_adj _ _ _).mp hw
    exact has.mpr ⟨e,g,touch⟩
  have contained : support F (insert v (neighbors G v)) ⊆ support G T :=
    (union_subset (sub.trans (union_subset (Subset.refl _) all)) all).trans subset_union_left
  have le := c.leastCost h ok (card_le_card contained)
  omega

theorem start (line : Lines) {A : Extra v} (s : Scene G A)
    (gain : cofactor n (without G v) + 4 ≤ cofactor n G)
    (small : price (insert v (neighbors G v)) G ≤ cofactor n (without G v) + 6) :
    ∃ U : Finset (Fin n), ∃ Q : Trace U, ∃ B, Minimal Q B := by
  obtain ⟨_,_,h,_,_,ok⟩ := switch line s (t:=2) le_rfl (by omega)
  exact minimize h ok

end Graver.TraceBuild

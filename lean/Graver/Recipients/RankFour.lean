import Graver.Recipients.RigidStar
import Graver.Recipients.AtMostOne

/-! Elimination of a surjective multiplier map when a second six is present. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

open Isolated
variable {n : ℕ}

theorem rigid_inside {F H : Family (Edge n)} {i a : Fin n}
    (h : FirstFailure n) (off : incl F (oldPairs i)) (inc : incl F H)
    (rank : cofactor n (without H a) = cofactor n (without F a))
    (clique : incl (onSet (shell H a)) H) (U : Finset (Fin n))
    (sub : U ⊆ shell H a) (ia : i ∉ U) (out : a ∉ U) (u : Velocity n) (hu : u ∈ velocities F) :
    ∀ r ∈ U, ∀ s ∈ U, pairRate r s u = 0 := by
  intro r hr s hs
  by_cases eq : r = s
  · simp [eq,pairRate]
  obtain ⟨e,tr,ts⟩ := between eq
  have eu : onSet U e := cross_on (Subset.refl _) (Subset.refl _) e
    ⟨r,hr,s,hs,eq,tr,ts⟩
  have m : without H a e := ⟨clique _ ⟨sub eu.1,sub eu.2⟩,fun t => out (inside eu t)⟩
  have span : (cofactor n).spans (without F a) e := by
    apply le_antisymm _ ((cofactor n).self_le _ _)
    rw [← rank]
    apply (cofactor n).mono
    rintro _ (mem|rfl)
    · exact ⟨inc _ mem.1,mem.2⟩
    exact m
  have old : oldPairs i e := away.mpr fun t => ia (inside eu t)
  rw [edge_rate eq tr ts]
  exact (compare_edge h off old).mp ((cofactor n).spans_mono
    (fun _ t => t.1) span) _ hu

variable {F : Family (Edge (n+1))} {i a : Fin (n+1)}
    {A B : Finset (Fin (n+1))}
    {W : Type} [AddCommGroup W] [Module (FieldAt (n+1)) W]
    {Q : W →ₗ[FieldAt (n+1)] Form (n+1)}
    {x : Col (n+1)} {M : B → W →ₗ[FieldAt (n+1)] DualCol (n+1)}
    {c : B → FieldAt (n+1)} {d : W →ₗ[FieldAt (n+1)] DualCol (n+1)}

theorem shell_absurd {H : Family (Edge (n+1))}
    (h : FirstFailure (n+1)) (off : incl F (oldPairs i)) (inc : incl F H)
    (rank : cofactor (n+1) (without H a) = cofactor (n+1) (without F a))
    (clique : incl (onSet (shell H a)) H) (near : 2 ≤ (neighbors F a ∩ shell H a).card)
    (u : Velocity (n+1)) (hu : u ∈ velocities F) (T : Finset (Fin (n+1))) (cnt : T.card = 2)
    (sub : T ⊆ shell H a) (it : i ∉ T) (at' : a ∉ T)
    (live : ∀ b ∈ T, -pairRate a b u ≠ 0)
    (old : ∀ b ∈ T, -pairRate a b u ∈ Set.range (renameField a)) : False := by
  obtain ⟨Z,s,hz⟩ := exists_subset_card_eq near
  have zn : Z ⊆ neighbors F a := s.trans inter_subset_left
  have zs : Z ⊆ shell H a := s.trans inter_subset_right
  have iz : i ∉ Z := by
    intro m
    obtain ⟨_,e,t,_,r⟩ := (One.graph_adj _ _ _).mp (zn m)
    exact away.mp (off _ t) r
  have az : a ∉ Z := fun m => off_neighbors (zn m)
  have dis : Disjoint T Z := Finset.disjoint_left.mpr (fun _ m t =>
    live _ m (by rw [star_zero (zn t) hu,neg_zero]))
  have four : (T ∪ Z).card = 4 := by rw [card_union_of_disjoint dis,hz,cnt]
  have ao : a ∉ T ∪ Z := by simp [at',az]
  have io : i ∉ T ∪ Z := by simp [it,iz]
  have rigid := rigid_inside h off inc rank clique _ (union_subset sub zs) io ao u hu
  have zero := no_rigid_old four ao u rigid (by
    intro b hb
    rcases mem_union.mp hb with m|m
    · exact old _ m
    exact ⟨0, by rw [star_zero (zn m) hu,neg_zero,map_zero]⟩)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < T.card by omega)
  exact live _ hb (by rw [zero _ (mem_union_left _ hb),neg_zero])

variable [FiniteDimensional (FieldAt (n+1)) W]

theorem rank_four_impossible (law : FlatFormula (n+1)) (h : FirstFailure (n+1))
    (off : incl F (oldPairs i)) (ia : i ∉ A) (ib : i ∉ B) (ha : a ∈ A)
    (g : StackHyp A B x Q M) (eq : ∀ b, M b = c b • d)
    (model : CrossModel F A B Q c d) (rates : InternalRates F A B Q c d)
    (onto : Function.Surjective d) (b : B) (hb : c b = 1)
    {U : Finset (Fin (n+1))} (s : A ⊆ U) (t : B ⊆ U) (sub : incl F (onSet U))
    (cap : spatial (n+1) (onSet U) = spatial (n+1) F + 4)
    (cost : spatial (n+1) F = spatial (n+1) (without F a) + 5) (deg : valence F a = 5) :
    False := by
  obtain ⟨dis,two,_⟩ := g.consequences eq
  have live : c b ≠ 0 := hb.symm ▸ one_ne_zero
  have old (j : B) : c j ∈ Set.range (renameField a) := by
    simpa only [hb,div_one] using constant_ratios g.four ha dis model onto s t sub cap cost deg b live j
  have unique := at_most_one h off ia ib ha dis g eq two onto rates old
  let H := expansion F {a} B
  have inc : incl F H := enlarged _ _ _
  have ab : a ∉ B := Finset.disjoint_left.mp dis ha
  have ne : i ≠ a := fun e => ia (e.symm ▸ ha)
  have act : b.val ∈ active c := (active_iff _ b).mpr live
  have model' := restrict_model model ha
  have upper := six_cap h off ne ib ab model' act deg
  have ad : Disjoint ({a} : Finset (Fin (n+1))) B := by simp [ab]
  have near : B ⊆ neighbors H a := cross_subset (added _ _ _) ad (mem_singleton_self a)
  obtain ⟨D,hD⟩ := four_eval g.four {a} (by simp) (fun _ => 1)
  obtain ⟨w,rfl⟩ := onto D
  have da : d w (P a) = 1 := hD ⟨a,by simp⟩
  have alive : Live d a := ⟨w,da.symm ▸ one_ne_zero⟩
  have body (j) (hj : j ∈ active c) : j ∈ shell H a :=
    (on_body law h off (by simp [ne]) ib ad model' two (mem_singleton_self _) alive hj).1
  obtain ⟨rank,clique,many⟩ :=
    single_shell law (cl_closed _) inc deg upper g.five near unique (body _ act)
  obtain ⟨u,hu,r,_⟩ := model.realizes w
  obtain ⟨T,ts,cnt⟩ := exists_subset_card_eq two
  have tb := ts.trans (active_sub c)
  have rate (y) (m : y ∈ T) : -pairRate a y u = c ⟨y,tb m⟩ := by
    simpa only [da,mul_one] using r a ha ⟨y,tb m⟩
  exact shell_absurd h off inc rank clique many u hu T cnt
    (fun _ m => body _ (ts m)) (fun m => ib (tb m)) (fun m => ab (tb m))
    (fun y m => by rw [rate _ m]; exact (active_iff _ _).mp (ts m))
    (fun y m => by rw [rate _ m]; exact old _)

end Graver.Recipients

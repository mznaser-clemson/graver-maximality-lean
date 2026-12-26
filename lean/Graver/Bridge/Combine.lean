import Graver.Bridge.Rates
import Graver.Frame.Generic

/-! Connect the generic graph, the old rate coefficients and the actual
three new indeterminates to the local classification. -/
noncomputable section
namespace Graver.Bridge
open Spokes Complete Spatial Spatial.Frame Generic
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

theorem Chart.symm (q : Chart B v) (i j : Label B v) : q.R i j = q.R j i := by
  apply LinearMap.ext
  intro m
  rw [q.eval,q.eval,exchange]

theorem Chart.grid {A : Family (Edge (n+1))} {w : Fin (n+1)}
    (q : Chart A w) (i j : Label A w) :
    q.R i j (left _) ∈ Set.range (Isolated.renameField w) ∧
    q.R i j (right _) ∈ Set.range (Isolated.renameField w) := by
  have aux (i j : Label A w) (lt : i.val < j.val) :
      q.R i j (left _) ∈ Set.range (Isolated.renameField w) ∧
      q.R i j (right _) ∈ Set.range (Isolated.renameField w) := by
    let e : Edge (n+1) := ⟨(i.val,j.val),lt⟩
    have he : onSet (neighbors A w) e := ⟨i.property,j.property⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := q.descend e (pair_old he)
    obtain ⟨x,y⟩ := q.edge_values he
    exact ⟨⟨-a,by rw [map_neg,ha]; exact x.symm⟩,
      ⟨-b,by rw [map_neg,hb]; exact y.symm⟩⟩
  rcases lt_trichotomy i.val j.val with l|eq|g
  · exact aux i j l
  · rw [Subtype.ext eq,q.Rdiag]
    exact ⟨⟨0,map_zero _⟩,⟨0,map_zero _⟩⟩
  · rw [q.symm]
    exact aux j i g

theorem Chart.represents (q : Chart B v) (p : Frame (Label B v) (FieldAt n) (Aug n))
    (hp : ∀ i, p.P i = P i.val) : p.Represents q.R q.rep := by
  intro i j m
  rw [hp,hp,q.eval]
  simp only [rep,LinearMap.comp_apply,P_apply]
  exact (mixed i.val j.val (q.motion m)).symm

def Affine (q : Chart B v) : Prop :=
  ∀ m, ∃ T : Rate (FieldAt n) (Aug n) →ₗ[FieldAt n] Aug n,
    ∀ i : Label B v, T (P i.val) = q.rep i m

def PivotData (q : Chart B v) (k l : Label B v) : Prop :=
  ∃ p : Frame (Label B v) (FieldAt n) (Aug n),
    (∀ i, p.P i = P i.val) ∧ p.Pivot q.R k l ∧
    (∃ u : Label B v → Plane n →ₗ[FieldAt n] Aug n, p.Represents q.R u ∧ Pinned u k l) ∧
    (∀ a b, Triangle q.R a b → (a = k ∧ b = l) ∨ (a = l ∧ b = k)) ∧
    (∀ i, i ≠ k → i ≠ l → q.R k i (1,q.t) ≠ 0 ∧ q.R l i (1,q.t) ≠ 0)

set_option maxHeartbeats 600000 in
theorem Chart.split {A : Family (Edge (n+1))} {w : Fin (n+1)}
    (q : Chart A w) (h : FirstFailure (n+1)) (basis : Witness A) (low : valence A w = 5) :
    ((¬ ∃ k l, Triangle q.R k l) ∧ Affine q) ∨ ∃ k l, PivotData q k l := by
  classical
  letI := (Isolated.renameField w).toAlgebra
  obtain ⟨p,r,d,hp,hr,hd⟩ := Generic.data low
  choose a ha using fun i j => (q.grid i j).1
  choose b hb using fun i j => (q.grid i j).2
  let m : Plane (n+1) := (1,q.t)
  let u := augment w (q.motion m)
  have nw : m ≠ 0 := by simp [m]
  have self : P w u = 0 := by
    rw [P_apply]
    exact diagonal w (q.motion m)
  have bars (i : Label A w) : P w (q.rep i m) + p.P i u = 0 := by
    rw [hp,P_apply,P_apply]
    change evaluate w (augment i.val (q.motion m)) + evaluate i.val (augment w (q.motion m)) = 0
    rw [mixed,q.extension,neg_zero]
  have dim : Module.finrank (FieldAt (n+1)) (Plane (n+1)) = 2 := by
    unfold Plane
    rw [Module.finrank_prod,Module.finrank_self]
  rcases p.classificationAtPoint q.R q.rep (S:=FieldAt n) (axes (n+1)) r hr
    (pos w) (Generic.independent w) (q.represents p hp) (q.noFour h basis low) dim
    q.Rdiag (left _) (right _) q.rank d hd a b ha hb m u nw self bars
    with ⟨none,aff⟩|⟨k,l,piv,pin,uniq,cross⟩
  · left
    refine ⟨none,fun x => ?_⟩
    obtain ⟨T,eq⟩ := aff x
    exact ⟨T,fun i => by rw [← hp,eq]⟩
  · exact .inr ⟨k,l,p,hp,piv,pin,uniq,cross m u nw self bars⟩

end Graver.Bridge


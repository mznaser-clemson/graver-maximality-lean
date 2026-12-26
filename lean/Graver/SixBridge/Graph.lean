import Graver.SixBridge.Stack
/-! # The two-dimensional subspace obtained by restoring the degree-six vertex -/
noncomputable section
namespace Graver.SixBridge
open Spokes Complete Finset Module Bridge Generic Stack Recipients Isolated Spatial
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {G F : Family (Edge n)} {i v : Fin n} {A B : Finset (Fin n)}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

namespace Data
variable (D : Data G i v)

def project : Plane n →ₗ[FieldAt n] Space n :=
  D.q.read.comp D.c.motion

def E := LinearMap.range D.project

theorem extend_read (u : Velocity n) (hu : u ∈ velocities (without G i)) :
    D.q.read u ∈ D.E := by
  let t := (u (loadRow D.c.e),u (loadRow D.c.f))
  refine ⟨t,D.q.read_equal ?_⟩
  intro e he
  have old : oldPairs i e := away.mpr
    (fun r => ((rest_iff _).mp (inside he r)).1 rfl)
  exact (sub_eq_zero.mp (killEdge (D.c.residual u hu) old)).symm

theorem on_graph (m : Plane n) (x y : Label G i) :
    D.Q (D.project m) (P x.val) (P y.val) = D.c.R x y m := by
  obtain ⟨L,rep⟩ := D.aff m
  let W := fun j => D.U (D.a j)
  let lab (j : J) : Label G i := ⟨D.a j,(mem_erase.mp (D.mem j)).2⟩
  have valid : D.c.motion m ∈ velocities (doubleDelete G i v) :=
    Twin.vel_anti (fun _ h => h.1) (chartOld D.c m)
  have agree (j k : J) : (W k (D.base j) + W j (D.base k)) (D.project m) =
      evalPair (dualize L) (D.base j) (D.base k) := by
    rw [D.points,D.points]
    change D.U (D.a k) (P (D.a j)) (D.q.read (D.c.motion m)) +
      D.U (D.a j) (P (D.a k)) (D.q.read (D.c.motion m)) = _
    rw [D.rate,D.q.pair _ valid _ _ (first_mem (D.mem j)) (first_mem (D.mem k))]
    exact ((chartPair D.c m L rep (lab j) (lab k)).trans (D.c.eval (lab j) (lab k) m)).symm
  exact (compareQ D.base W _ (dualize L) agree (P x.val) (P y.val)).trans
    (chartPair D.c m L rep x y)

theorem eval_edge (m : Plane n) (e : Edge n) (he : onSet (neighbors G i) e) :
    D.Q (D.project m) (P e.val.1) (P e.val.2) = -D.c.motion m (loadRow e) := by
  rw [D.on_graph m ⟨_,he.1⟩ ⟨_,he.2⟩,D.c.eval,pair_value]

theorem injective : Function.Injective (D.Q.comp D.project) := by
  intro x y eq
  change D.Q (D.project x) = D.Q (D.project y) at eq
  have z (e : Edge n) (he : onSet (neighbors G i) e) :
      D.c.motion x (loadRow e) = D.c.motion y (loadRow e) := by
    apply neg_injective
    rw [← D.eval_edge _ _ he,← D.eval_edge _ _ he,eq]
  have g := z D.c.e D.c.he
  have h := z D.c.f D.c.hf
  simp [Chart.motion,D.c.xe,D.c.ye,D.c.xf,D.c.yf] at g h
  exact Prod.ext g h

theorem dim : finrank (FieldAt n) ↥D.E = 2 := by
  have inj : Function.Injective D.project :=
    fun _ _ eq => D.injective (congrArg D.Q eq)
  rw [E,LinearMap.finrank_range_of_inj inj]
  change finrank (FieldAt n) (FieldAt n × FieldAt n) = 2
  rw [finrank_prod,finrank_self]

theorem faithful {w : Space n} (hw : w ∈ D.E) (zero : D.Q w = 0) : w = 0 := by
  obtain ⟨m,rfl⟩ := hw
  have eq : m = 0 := D.injective (by simpa using zero)
  simp [eq]

theorem at_point {w : Space n} (hw : w ∈ D.E) : D.Q w (P v) (P v) = 0 := by
  obtain ⟨m,rfl⟩ := hw
  let x : Label G i := ⟨v,D.iv⟩
  exact (D.on_graph m x x).trans (by rw [D.c.Rdiag,LinearMap.zero_apply])

theorem at_row {w : Space n} (hw : w ∈ D.E) (b : second G i v) : D.M b w (P v) = 0 := by
  obtain ⟨m,rfl⟩ := hw
  obtain ⟨L,rep⟩ := D.aff m
  let W := fun j => D.U (D.a j)
  let f := Module.Dual.eval (FieldAt n) (Aug n) (augment b.val (D.c.motion m))
  have valid : D.c.motion m ∈ velocities (doubleDelete G i v) :=
    Twin.vel_anti (fun _ h => h.1) (chartOld D.c m)
  have agree (k : J) : (D.U b.val (D.base k) + W k (P b.val)) (D.project m) =
      f (D.base k) + dualize L (D.base k) (P b.val) := by
    rw [D.points]
    change D.U b.val (P (D.a k)) (D.q.read (D.c.motion m)) +
        D.U (D.a k) (P b.val) (D.q.read (D.c.motion m)) =
      P (D.a k) (augment b.val (D.c.motion m)) + P b.val (L (P (D.a k)))
    rw [D.rate,D.q.pair _ valid _ _ (first_mem (D.mem k)) (second_mem b.property),
      rep ⟨D.a k,(mem_erase.mp (D.mem k)).2⟩,P_apply,P_apply]
    exact (mixed _ _ _).symm
  apply (compareD D.base W _ (dualize L) (P b.val) (D.U b.val) f agree (P v)).trans
  change P v (augment b.val (D.c.motion m)) + P b.val (L (P v)) = 0
  rw [rep ⟨v,D.iv⟩]
  exact secondBar _ (chartOld D.c m) b.val b.property ((One.graph_adj _ _ _).mp D.iv).1

end Data
end Graver.SixBridge

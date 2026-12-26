import Graver.Boundary.Match
noncomputable section
namespace Graver.Boundary
open Spokes Complete Finset Comparison FlatProof
open scoped Classical
variable {n : ℕ} {G F : Family (Graver.Edge n)} {v u : Fin n}
  {T S : Finset (Fin n)} {e : Graver.Edge n}
set_option maxHeartbeats 650000
open CofactorFan hiding active
variable {P : Trace T} {A : Extra u}

theorem initial_scene (bad : ¬ Comparison.DoubleV) :
    ∃ n, ∃ G : Family (Graver.Edge n), ∃ u : Fin n, Nonempty (Scene G (Extra.empty u)) ∧
      cofactor n (without G u) + 4 ≤ cofactor n G := by
  unfold DoubleV at bad
  push_neg at bad
  obtain ⟨n,G,u,D,e,f,e',f',a,b,old,t,t',ha,hb,ne,miss⟩ := bad
  have five := fan_degree D
  have upper := rank_bound (cofactor n) G
  have size := Graver.partition G u
  let A := Extra.empty u
  have eq : ∀ F, A.rank F = cofactor n F := Extra.empty_rank
  have low : A.rank G ≤ A.rank (without G u) + 4 := by rw [eq,eq]; omega
  have q : A.two (without G u) (D.pair e) (D.pair f) := by
    rw [Extra.two,eq,eq]; exact t
  have r : A.two (without G u) (D.pair e') (D.pair f') := by
    rw [Extra.two,eq,eq]; exact t'
  refine ⟨n,G,u,⟨fromVees A D low q r ha hb ne⟩,?_⟩
  have h := A.lower_four (G:=G) (by omega) (D.pair_on e)
  rw [A.grows.mp (A.two_iff.mp q).1,eq,eq] at h
  omega

end Graver.Boundary

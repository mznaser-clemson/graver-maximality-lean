import Graver.SixBridge.Old
import Graver.SixBridge.Restore
/-! # The graph supplies both rate lists and the full stack -/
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

theorem triangle (w : Witness G) (low : valence G i = 5) (ai : ¬ HasPivot G i)
    (T : Finset (Fin n)) (card : T.card = 3) (sub : T ⊆ first G i v) :
    ∃ m ∈ D.E, ∃ a ∈ T, ∃ b ∈ T, D.Q m (P a) (P b) ≠ 0 := by
  by_contra! no
  have inside : T ⊆ neighbors G i := fun _ h => (mem_erase.mp (sub h)).2
  apply ai
  refine ⟨T,card,inside,fun e he => (D.c.closed w low ⟨inside he.1,inside he.2⟩).mpr ?_⟩
  apply LinearMap.ext
  intro m
  exact (D.on_graph m _ _).symm.trans (no _ ⟨m,rfl⟩ _ he.1 _ he.2)

theorem stack : StackHyp (first G i v) (second G i v) (P v) D.Q D.M := by
  refine ⟨D.four,D.five,?_,?_,?_,?_,?_,D.joint,D.rankQ,⟨D.E,D.dim,D.extension⟩⟩
  · change finrank (FieldAt n) (Fin 4 → FieldAt n) = 4
    rw [finrank_pi,Fintype.card_fin]
  · exact fun w u v => add_comm _ _
  · intro w a ha
    rw [D.q_apply,D.interp _ ha,D.self,add_zero]
  · intro w b
    rw [D.q_apply,D.m_apply,D.self,zero_add,two_mul]
  intro w b hb z
  rw [D.q_apply,D.m_apply,D.interp _ hb,add_comm]

theorem lists {c : second G i v → FieldAt n} {d : Space n →ₗ[FieldAt n] DualCol n}
    (factor : ∀ b, D.M b = c b • d) :
    CrossModel (doubleDelete G i v) (first G i v) (second G i v) D.Q c d ∧
    InternalRates (doubleDelete G i v) (first G i v) (second G i v) D.Q c d := by
  have cross (w : Space n) (a) (ha : a ∈ first G i v) (b : second G i v) :
      -pairRate a b.val (D.q.move w) = c b * d w (P a) := by
    rw [← D.ab w a ha b,factor]
    rfl
  have internal (w : Space n) (b j : second G i v) :
      pairRate b.val j.val (D.q.move w) = D.Q w (P b.val) (P j.val) -
        c b * d w (P j.val) - c j * d w (P b.val) := by
    rw [D.bb,factor,factor]
    rfl
  refine ⟨⟨?_,?_⟩,fun w => ⟨_,D.q.moves w,cross w,internal w⟩⟩
  · intro u hu
    refine ⟨D.q.read u,fun a ha b => ?_⟩
    rw [← cross _ _ ha b,D.q.pair _ hu _ _ (first_mem ha) (second_mem b.property)]
  intro w
  refine ⟨_,D.q.moves w,cross w,fun a ha b hb => (D.aa w a ha b hb).symm,?_⟩
  intro zero b hb j hj
  simpa only [zero,LinearMap.zero_apply,mul_zero,sub_zero] using internal w ⟨b,hb⟩ ⟨j,hj⟩

include D in
theorem supplies : Model G i v :=
  ⟨D.Q,D.M,D.stack,fun _ _ factor => D.lists factor⟩

end Data

theorem model (h : FirstFailure n) (w : Witness G)
    (li : valence G i = 5) (ai : ¬ HasPivot G i) (vi : v ∈ neighbors G i)
    (lv : valence G v = 6) : Model G i v := by
  obtain ⟨D⟩ := make h w li ai vi lv
  exact D.supplies

end Graver.SixBridge

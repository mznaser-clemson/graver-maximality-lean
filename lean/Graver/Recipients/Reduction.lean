import Graver.Recipients.RankFour

/-! Deduction of the complete recipient clause from the six-neighbor
stack model and the exclusion of rank two. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

open Distribution
variable {n : ℕ} {G : Family (Edge n)} {i v a : Fin n}

def OneStack (G : Family (Edge n)) (i v : Fin n) : Prop :=
  ∃ (Q : (J → FieldAt n) →ₗ[FieldAt n] Form n)
    (M : second G i v → (J → FieldAt n) →ₗ[FieldAt n] DualCol n),
    StackHyp (first G i v) (second G i v) (P v) Q M ∧ RankOne M ∧
      ∀ (c : second G i v → FieldAt n) (d : (J → FieldAt n) →ₗ[FieldAt n] DualCol n),
        (∀ b, M b = c b • d) →
          CrossModel (doubleDelete G i v) (first G i v) (second G i v) Q c d ∧
          InternalRates (doubleDelete G i v) (first G i v) (second G i v) Q c d

theorem pointwise (law : FlatFormula n) (h : FirstFailure n) (w : Witness G)
    (low : valence G i = 5) (vi : v ∈ neighbors G i) (degree : valence G v = 6)
    (ha : a ∈ first G i v) (deg : valence G a = 6) (data : OneStack G i v) :
    Local G i v a := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨Q,M,g,one,bridge⟩ := data
    obtain ⟨c,b,hb,eq⟩ := g.factor one
    obtain ⟨model,rates⟩ := bridge c (M b) eq
    obtain ⟨dis,_,rank⟩ := g.consequences eq
    rcases rank with three|onto
    · exact local_of_three law h vi ha deg g eq model three
    have off : incl (doubleDelete G i v) (oldPairs i) := fun _ m => away.mpr m.1.2
    have ia : i ∉ first G i v := fun m => off_neighbors (mem_erase.mp m).2
    have ib : i ∉ second G i v := by simp [second]
    have da : valence (doubleDelete G i v) a = 5 := by
      have := first_count dis ha
      omega
    obtain ⟨cap,cost⟩ := double_rank h w low degree vi
    exact (rank_four_impossible law h off ia ib ha g eq model rates onto b hb
      (first_sub G i v) (second_sub G i v) subRest cap (by rw [← da]; exact cost a) da).elim

theorem six_of_one_stack (law : ∀ n, FlatFormula n)
    (stackData : ∀ n, FirstFailure n → ∀ G : Family (Edge n), Opt G →
      ∀ i ∈ affineLows G, ∀ v ∈ six G (neighbors G i), OneStack G i v) : Six := by
  intro n h G opt
  apply choose_recipients
  intro i mi v mv a ma da
  obtain ⟨vi,six⟩ := mem_filter.mp mv
  have low : valence G i = 5 := ((Twin.low_iff _ _).mp mi).1
  exact pointwise (law n) h opt.1 low vi six ma da (stackData n h G opt i mi v mv)

end Graver.Recipients

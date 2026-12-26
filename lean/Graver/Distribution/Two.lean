import Graver.Anchor.Finish
import Graver.FlatProof.DropBound
import Graver.Recipients.Reduction

namespace Graver.Distribution
open Spokes Comparison Graver.Recipients Twin Finset

def ModelWithRankOne : Prop :=
  ∀ n, FirstFailure n → ∀ G : Family (Edge n), Opt G →
    ∀ i ∈ affineLows G, ∀ v ∈ six G (neighbors G i), OneStack G i v

theorem of_doubleV_and_stack (dv : DoubleV) (models : ModelWithRankOne) : RankEquality :=
  from_six (FlatProof.formula_of_doubleV dv)
    (six_of_one_stack (FlatProof.formula_of_doubleV dv) models)

end Graver.Distribution

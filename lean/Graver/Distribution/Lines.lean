import Graver.FlatProof.DropBound
import Graver.Recipients.RankTwo
import Graver.Anchor.Finish
import Graver.TraceBuild.Solve
/-! The remaining input is a line of cofactor rates supported on six labels. -/
namespace Graver
theorem equality_of_lines (line : TraceBuild.Lines) : RankEquality :=
  let law := FlatProof.formula_of_doubleV (TraceBuild.solve line)
  Distribution.from_six law (Recipients.six_of_formula law)
end Graver

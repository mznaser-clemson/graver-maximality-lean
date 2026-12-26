import Graver
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  for (n, info) in env.constants do
    if (`Graver).isPrefixOf n then
      if let .thmInfo _ := info then names := names.push n
  if names.isEmpty then throwError "No project theorems"
  let (_, used) := ((names.forM CollectAxioms.collect).run env).run {}
  for a in used.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Checked dependencies of Graver theorems. Axioms: {used.axioms}"

#print axioms Graver.conditional_equality
#print axioms Graver.through_eleven
#print axioms Graver.FirstFailure.basis
#print axioms Graver.motion_line
#print axioms Graver.motion_plane
#print axioms Graver.independent_rates
#print axioms Graver.no_four
#print axioms Graver.stress_line
#print axioms Graver.neighbor_gain
#print axioms Graver.four_spokes
#print axioms Graver.One.oneExtension
#print axioms Graver.Deletion.Signed.restored_factorization
#print axioms Graver.Spokes.fiveSpokes
#print axioms Graver.Spatial.Frame.classificationAtPoint
#print axioms Graver.Deletion.rank_reduction
#print axioms Graver.Deletion.Minors.constant_combination
#print axioms Graver.Deletion.Cross.impossible_transport
#print axioms Graver.Deletion.Common.cross_factor
#print axioms Graver.Spokes.BodyCounts.two_sixes
#print axioms Graver.Charge.no_distribution
#print axioms Graver.Bridge.five_neighbor_classification
#print axioms Graver.Bridge.pivot_full
#print axioms Graver.Bridge.all_affine
#print axioms Graver.Bridge.twin_budget
#print axioms Graver.Stack.isolated
#print axioms Graver.Placement.exists_real
#print axioms Graver.Placement.kernel_dim
#print axioms Graver.Deletion.affineNearby
#print axioms Graver.Deletion.Cone.incident_bound
#print axioms Graver.Deletion.Cone.lists
#print axioms Graver.Deletion.Anchors.restore_from_one
#print axioms Graver.Deletion.Coprime.Pinned.graph_charts
#print axioms Graver.Divisor.impossible_generic
#print axioms Graver.Deletion.proposition_six_one
#check Graver.Bridge.pivot_full
#check Graver.Bridge.all_affine
#check Graver.Stack.isolated
#check Graver.Deletion.proposition_six_one
#print Graver.Deletion.Cone.CofactorFlatLaw
#check Graver.through_eleven
#check Graver.conditional_equality
#print Graver.WeakOrder
#print Graver.GeometricStep
#print axioms Graver.Twin.twin_interpolation
#print axioms Graver.Twin.gain_one
#print axioms Graver.Comparison.weak_of_formula
#print axioms Graver.Comparison.xandv_of_formula
#print axioms Graver.Sharing.exclusive
#print axioms Graver.Mover.single
#print axioms Graver.Distribution.route
#print axioms Graver.Distribution.equality
#check Graver.Distribution.equality
#print Graver.Comparison.FlatFormula
#print Graver.Distribution.Single
#print Graver.Distribution.Many
#print Graver.Distribution.Mixed
#print Graver.Distribution.Six
#print Graver.Distribution.Recipients
#print axioms Graver.Several.fixed_ratio
#print axioms Graver.Several.pivot_gain
#print axioms Graver.Mixed.mixed_bound
#print axioms Graver.Mover.selected_single
#print axioms Graver.Star.pins
#print axioms Graver.Several.pins_false
#print axioms Graver.Distribution.from_anchors
#check Graver.Distribution.from_anchors
#print Graver.Distribution.Anchors
#print Graver.Star.Input
#print axioms Graver.PairBase.base
#print axioms Graver.Distribution.anchor_identities
#print axioms Graver.Distribution.from_six
#print axioms Graver.FlatProof.low_drop
#print axioms Graver.FlatProof.formula_of_doubleV
#print axioms Graver.Recipients.six_of_one_stack
#print axioms Graver.Distribution.of_doubleV_and_stack
#check Graver.Distribution.of_doubleV_and_stack
#print Graver.Comparison.DoubleV
#print Graver.Distribution.ModelWithRankOne
#print Graver.Recipients.OneStack
#print axioms Graver.Boundary.cap
#print axioms Graver.TraceBuild.solve
#print axioms Graver.Recipients.six_of_formula
#print axioms Graver.equality_of_lines
#check Graver.equality_of_lines
#print Graver.TraceBuild.Lines
#print axioms Graver.BadLine.exists_line
#print axioms Graver.cofactor_doubleV
#print axioms Graver.cofactor_formula
#print axioms Graver.ranks
#print axioms Graver.Abstract.spatial_axioms
#print axioms Graver.Abstract.upper
#print axioms Graver.maximality
#print axioms Graver.graver
#print Graver.Spokes.Rank
#print Graver.Abstract.Axioms
#print Graver.spatial
#print Graver.cofactor
#print Graver.RankEquality
#check Graver.ranks
#check Graver.maximality
#check Graver.graver
#print axioms Graver.deletion_bound
#print axioms Graver.spatial_formula
#print axioms Graver.Planar.ranks
#print axioms Graver.real_maximality
#print axioms Graver.theorem_2_1
#check Graver.deletion_bound
#check Graver.spatial_formula
#check Graver.theorem_2_1

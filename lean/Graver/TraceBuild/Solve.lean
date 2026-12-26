import Graver.TraceBuild.Replace
import Graver.Boundary.Initial
import Graver.Boundary.Cap
/-! # Double-V from the polynomial line and the local filling bound -/
noncomputable section
namespace Graver.TraceBuild
open Spokes Complete Finset Comparison FlatProof Boundary
open CofactorFan hiding active
open scoped Classical

theorem solve (line : Lines) : Comparison.DoubleV := by
  by_contra bad
  obtain ⟨n,G,u,⟨s⟩,gain⟩ := initial_scene bad
  obtain ⟨T,P,F,c⟩ := start line s gain (Boundary.cap s (empty_compatible G u))
  obtain ⟨v,m,out,d⟩ := local_low c.toCase
  obtain ⟨A,eq⟩ := P.matrix v out
  exact replace line c m out eq d (fun s' => Boundary.cap s' (compatible c m out eq))

end Graver.TraceBuild

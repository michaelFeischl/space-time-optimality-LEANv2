module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildSupport

@[expose] public section

open Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- The second ordered child has vertices `(a₂,m,a₁)` and toggled type. -/
noncomputable def rightChild (t : TwoDimNVBTriangle) : TwoDimNVBTriangle := by
  let a := t.triangle.points 0
  let b := t.triangle.points 1
  let c := t.triangle.points 2
  let m := t.edgeMidpoint
  have hbase : AffineIndependent ℝ ![a, b, c] := by
    convert t.triangle.independent using 1
    funext i
    fin_cases i <;> rfl
  have hp : AffineIndependent ℝ ![b, c, a] := hbase.comm_left.comm_right
  have hm : AffineIndependent ℝ ![b, c, m] :=
    affineIndependent_of_affineIndependent_collinear_ne hp
      (by simpa only [Set.insert_comm] using t.midpoint_collinear)
      t.midpoint_ne_right
  have hchild : AffineIndependent ℝ ![c, m, b] := hm.comm_left.comm_right
  exact ⟨⟨![c, m, b], hchild⟩, t.kind + 1⟩

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality

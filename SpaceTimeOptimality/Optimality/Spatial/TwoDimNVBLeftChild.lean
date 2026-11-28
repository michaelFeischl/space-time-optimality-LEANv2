module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildSupport

@[expose] public section

open Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- The first ordered child has vertices `(a₀,m,a₁)` and toggled type. -/
noncomputable def leftChild (t : TwoDimNVBTriangle) : TwoDimNVBTriangle := by
  let a := t.triangle.points 0
  let b := t.triangle.points 1
  let c := t.triangle.points 2
  let m := t.edgeMidpoint
  have hbase : AffineIndependent ℝ ![a, b, c] := by
    convert t.triangle.independent using 1
    funext i
    fin_cases i <;> rfl
  have hp : AffineIndependent ℝ ![b, a, c] := hbase.comm_left
  have hm : AffineIndependent ℝ ![b, a, m] :=
    affineIndependent_of_affineIndependent_collinear_ne hp
      t.midpoint_collinear
      t.midpoint_ne_left
  have hchild : AffineIndependent ℝ ![a, m, b] := hm.comm_left.comm_right
  exact ⟨⟨![a, m, b], hchild⟩, t.kind + 1⟩

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality

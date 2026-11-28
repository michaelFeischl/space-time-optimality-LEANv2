module

public import SpaceTimeOptimality.Optimality.Spatial.PolygonalLipschitzDomain

/-!
# Compatible initial triangulation for planar newest-vertex bisection

This records the fixed tagged roots and their initial geometric compatibility.
Descendant mesh conformity and refinement properties are separate theorems.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- A compatible finite tagged NVB triangulation of the polygonal domain. -/
def PlaneNVBInitialV2 (Ω : Set NVBPlane) (r : ℕ) : Type :=
  {root : Fin r → TwoDimNVBTriangle //
    PolygonalLipschitzDomain Ω ∧
    Ω = interior (⋃ i : Fin r, (root i).triangle.closedInterior) ∧
    (∀ i j : Fin r, i ≠ j →
      (root i).triangle.closedInterior ∩ (root j).triangle.closedInterior =
        convexHull ℝ
          (Set.range (root i).triangle.points ∩
            Set.range (root j).triangle.points)) ∧
    (∀ i j : Fin r, i ≠ j →
      (root i).triangle.closedInterior ≠ (root j).triangle.closedInterior) ∧
    (∀ i j : Fin r, i ≠ j →
      (Set.range (root i).triangle.points ∩
        Set.range (root j).triangle.points).ncard = 2 →
        (({(root i).triangle.points 0, (root i).triangle.points 2} : Set NVBPlane) =
            (Set.range (root i).triangle.points ∩
              Set.range (root j).triangle.points) ↔
        ({(root j).triangle.points 0, (root j).triangle.points 2} : Set NVBPlane) =
            (Set.range (root i).triangle.points ∩
              Set.range (root j).triangle.points)))}

end SpaceTimeOptimality.Optimality

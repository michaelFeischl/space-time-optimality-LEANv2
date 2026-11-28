module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCell
public import SpaceTimeOptimality.Optimality.Spatial.OneDimOpenDomain
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The literal conforming degree-`p` FE space on a one-dimensional forest mesh. -/
@[expose] noncomputable def oneDimConformingFESpace
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount) :
    Set (SpatialH10 ⟨1, by decide⟩ domain.openDomain) :=
  {u | ∀ T ∈ M.cells,
    ∃ q : Polynomial.degreeLT ℝ (p.val + 1),
      ∀ᵐ x ∂((volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
          T.oneDimClosedCell),
        (let f : Lp ℝ 2
            (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
              u.value.val;
          f x) = q.1.eval (x 0)}

end SpaceTimeOptimality.Optimality

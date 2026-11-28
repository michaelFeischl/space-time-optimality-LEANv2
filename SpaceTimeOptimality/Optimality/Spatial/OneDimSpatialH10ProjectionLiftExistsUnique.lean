module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialL2ProjectionCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimOpenDomainBounded

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Every conforming one-dimensional FE L² projection has exactly one
`H₀¹` representative in the same conforming FE space. -/
theorem oneDimSpatialH10Projection_existsUnique
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, by decide⟩ domain.openDomain) :
    ∃! w : SpatialH10 ⟨1, by decide⟩ domain.openDomain,
      w ∈ oneDimConformingFESpace domain rootCount p M ∧
        w.value.val =
          oneDimSpatialL2Projection domain rootCount p M u.value.val := by
  have hproj : oneDimSpatialL2Projection domain rootCount p M u.value.val ∈
      oneDimConformingFESpaceL2 domain rootCount p M :=
    ((oneDimSpatialL2Projection_iff domain rootCount p M
      u.value.val (oneDimSpatialL2Projection domain rootCount p M u.value.val)).2 rfl).1
  obtain ⟨w, hw, hvalue⟩ := hproj
  refine ⟨w, ⟨hw, hvalue⟩, ?_⟩
  intro z hz
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  apply spatialH10ValueContinuousInternal_injective
    ⟨1, by decide⟩ domain.openDomain
  rw [spatialH10ValueContinuousInternal_apply,
    spatialH10ValueContinuousInternal_apply]
  exact hz.2.trans hvalue.symm

end SpaceTimeOptimality.Optimality

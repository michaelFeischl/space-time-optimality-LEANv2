module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEFiniteSpan
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimOpenDomainBounded
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Closedness of the actual one-dimensional conforming FE space in `H₀¹`. -/

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The exact conforming finite element set on an actual one-dimensional mesh
is closed in the spatial `H₀¹` topology. -/
theorem oneDimConformingFESpace_isClosed_H10_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
    IsClosed (oneDimConformingFESpace domain rootCount p M :
      Set (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain))) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let S := oneDimConformingFESpaceL2Submodule domain rootCount p M
  have hS : IsClosed (S : Set (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)) := by
    letI : FiniteDimensional ℝ S :=
      oneDimConformingFESpaceL2Submodule_finiteDimensional domain rootCount p M
    exact S.isClosed_of_finiteDimensional
  have heq : oneDimConformingFESpace domain rootCount p M =
      (spatialH10ValueContinuousInternal ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) ⁻¹'
        (S : Set (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)) := by
    ext u
    simp only [Set.mem_preimage]
    rw [oneDimConformingFESpaceL2Submodule_coe]
    constructor
    · intro hu
      change (spatialH10ValueContinuousInternal ⟨1, Nat.zero_lt_succ 0⟩
        domain.openDomain) u ∈ oneDimConformingFESpaceL2 domain rootCount p M
      refine ⟨u, hu, ?_⟩
      exact (spatialH10ValueContinuousInternal_apply _ _ u).symm
    · rintro ⟨v, hv, hvu⟩
      have hval : v.value.val = u.value.val := by
        simpa only [spatialH10ValueContinuousInternal_apply] using hvu
      have hvu' : v = u := by
        apply spatialH10ValueContinuousInternal_injective
          ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
        simpa only [spatialH10ValueContinuousInternal_apply] using hval
      simpa only [hvu'] using hv
  rw [heq]
  exact hS.preimage (spatialH10ValueContinuousInternal
    ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain).continuous

end SpaceTimeOptimality.Optimality

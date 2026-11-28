module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEFiniteSpan
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Complete
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGradientPairing
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The exact finite-dimensional FE `L²` image is closed in the ambient spatial `L²`. -/
theorem oneDimConformingFESpaceL2Submodule_isClosed
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    IsClosed (oneDimConformingFESpaceL2Submodule domain rootCount p M :
      Set (SpatialL2 ⟨1, by decide⟩ domain.openDomain)) := by
  let S := oneDimConformingFESpaceL2Submodule domain rootCount p M
  letI : FiniteDimensional ℝ S :=
    oneDimConformingFESpaceL2Submodule_finiteDimensional domain rootCount p M
  exact S.isClosed_of_finiteDimensional

theorem oneDimFEProjector_existsUnique_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (f : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    ∃! w : SpatialL2 ⟨1, by decide⟩ domain.openDomain,
      w ∈ oneDimConformingFESpaceL2 domain rootCount p M ∧
      ∀ z : SpatialL2 ⟨1, by decide⟩ domain.openDomain,
        z ∈ oneDimConformingFESpaceL2 domain rootCount p M →
          inner ℝ w z = inner ℝ f z := by
  let S := oneDimConformingFESpaceL2Submodule domain rootCount p M
  letI : FiniteDimensional ℝ S :=
    oneDimConformingFESpaceL2Submodule_finiteDimensional domain rootCount p M
  letI : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let w : SpatialL2 ⟨1, by decide⟩ domain.openDomain := S.starProjection f
  have hw : w ∈ S := S.starProjection_apply_mem f
  have hpair : ∀ z ∈ S, inner ℝ w z = inner ℝ f z := by
    intro z hz
    let zs : S := ⟨z, hz⟩
    have h := S.inner_orthogonalProjectionOnto_eq_of_mem_right zs f
    rw [S.coe_inner] at h
    simpa only [w, S.starProjection_apply, zs, Submodule.coe_mk] using h
  refine ⟨w, ?_, ?_⟩
  · constructor
    · rw [← oneDimConformingFESpaceL2Submodule_coe]
      exact hw
    · intro z hz
      apply hpair z
      rw [← oneDimConformingFESpaceL2Submodule_coe] at hz
      exact hz
  · intro v hv
    have hvS : v ∈ S := by
      have hv' := hv.1
      rw [← oneDimConformingFESpaceL2Submodule_coe] at hv'
      exact hv'
    have hvpair : ∀ z ∈ S, inner ℝ v z = inner ℝ f z := by
      intro z hz
      apply hv.2 z
      rw [← oneDimConformingFESpaceL2Submodule_coe]
      exact hz
    have hproj : S.starProjection f = v := by
      apply S.eq_starProjection_of_mem_of_inner_eq_zero hvS
      intro z hz
      rw [inner_sub_left, hvpair z hz, sub_self]
    exact hproj.symm

end SpaceTimeOptimality.Optimality

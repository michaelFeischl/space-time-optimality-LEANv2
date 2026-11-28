module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialL2ProjectionCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEProjectorExistence
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The exact FE `L²` submodule is complete because it is finite-dimensional. -/
noncomputable instance instCompleteSpaceOneDimConformingFESpaceL2Submodule
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    CompleteSpace (oneDimConformingFESpaceL2Submodule domain rootCount p M) := by
  letI : FiniteDimensional ℝ
      (oneDimConformingFESpaceL2Submodule domain rootCount p M) :=
    oneDimConformingFESpaceL2Submodule_finiteDimensional domain rootCount p M
  exact FiniteDimensional.completeSpace ℝ _

/-- The source-characterized FE projector is Mathlib's orthogonal projection
onto the exact FE `L²` image submodule. -/
theorem oneDimSpatialL2Projection_eq_starProjection
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (f : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    oneDimSpatialL2Projection domain rootCount p M f =
      (oneDimConformingFESpaceL2Submodule domain rootCount p M).starProjection f := by
  let S := oneDimConformingFESpaceL2Submodule domain rootCount p M
  have hmem : S.starProjection f ∈ S := S.starProjection_apply_mem f
  have hpair : ∀ z ∈ oneDimConformingFESpaceL2 domain rootCount p M,
        inner ℝ (S.starProjection f) z = inner ℝ f z := by
    intro z hz
    have hzS : z ∈ S := by
      rw [← oneDimConformingFESpaceL2Submodule_coe] at hz
      exact hz
    let zs : S := ⟨z, hzS⟩
    have h := S.inner_orthogonalProjectionOnto_eq_of_mem_right zs f
    rw [S.coe_inner] at h
    simpa only [S.starProjection_apply, zs, Submodule.coe_mk] using h
  symm
  apply (oneDimSpatialL2Projection_iff domain rootCount p M f (S.starProjection f)).mp
  constructor
  · rw [← oneDimConformingFESpaceL2Submodule_coe]
    exact hmem
  · exact hpair

/-- The FE projector fixes every value in the exact conforming FE `L²` image. -/
theorem oneDimSpatialL2Projection_apply_of_mem
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (f : SpatialL2 ⟨1, by decide⟩ domain.openDomain)
    (hf : f ∈ oneDimConformingFESpaceL2 domain rootCount p M) :
    oneDimSpatialL2Projection domain rootCount p M f = f := by
  rw [oneDimSpatialL2Projection_eq_starProjection]
  apply (oneDimConformingFESpaceL2Submodule domain rootCount p M).starProjection_eq_self_iff.mpr
  rw [← oneDimConformingFESpaceL2Submodule_coe] at hf
  exact hf

/-- Additivity of the source-characterized FE projector. -/
theorem oneDimSpatialL2Projection_add
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (f g : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    oneDimSpatialL2Projection domain rootCount p M (f + g) =
      oneDimSpatialL2Projection domain rootCount p M f +
        oneDimSpatialL2Projection domain rootCount p M g := by
  let S := oneDimConformingFESpaceL2Submodule domain rootCount p M
  rw [oneDimSpatialL2Projection_eq_starProjection,
    oneDimSpatialL2Projection_eq_starProjection,
    oneDimSpatialL2Projection_eq_starProjection]
  exact (S.starProjection).map_add f g

/-- Real homogeneity of the source-characterized FE projector. -/
theorem oneDimSpatialL2Projection_smul
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (c : ℝ) (f : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    oneDimSpatialL2Projection domain rootCount p M (c • f) =
      c • oneDimSpatialL2Projection domain rootCount p M f := by
  let S := oneDimConformingFESpaceL2Submodule domain rootCount p M
  rw [oneDimSpatialL2Projection_eq_starProjection,
    oneDimSpatialL2Projection_eq_starProjection]
  exact (S.starProjection).map_smul c f

/-- Continuity of the source-characterized FE projector on spatial `L²`. -/
theorem oneDimSpatialL2Projection_continuous
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount) :
    Continuous (oneDimSpatialL2Projection domain rootCount p M) := by
  let S := oneDimConformingFESpaceL2Submodule domain rootCount p M
  have hfun : oneDimSpatialL2Projection domain rootCount p M =
      (S.starProjection : SpatialL2 ⟨1, by decide⟩ domain.openDomain →
        SpatialL2 ⟨1, by decide⟩ domain.openDomain) := by
    funext f
    exact oneDimSpatialL2Projection_eq_starProjection domain rootCount p M f
  rw [hfun]
  exact S.starProjection.continuous

end SpaceTimeOptimality.Optimality

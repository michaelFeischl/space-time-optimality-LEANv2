module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellPolynomialLinearExistsUnique

/-! The uniquely determined physical-cell polynomial recovery map. -/

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Recover the physical degree-bounded polynomial of every FE value on an actual leaf. -/
noncomputable def PlaneNVBMeshV2.cellPolynomialLinear_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (node : PlaneNVBNode r)
    (hnode : node ∈ M.val.leafNodes) :
    planeNVBConformingFESubmoduleInternal p M →ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val :=
  Classical.choose (M.cellPolynomialLinear_existsUnique p node hnode)

end SpaceTimeOptimality.Optimality

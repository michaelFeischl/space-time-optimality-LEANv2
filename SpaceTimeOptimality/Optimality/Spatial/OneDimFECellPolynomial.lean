module
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellPolynomialUniqueInternal

/-! The unique polynomial representing an actual FE member on a physical cell. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

noncomputable def oneDimFECellPolynomial
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M)
    (T : {c : SpatialInterval // c ∈ M.cells}) :
    Polynomial.degreeLT ℝ (p.val + 1) :=
  Classical.choose (oneDimFE_cellPolynomial_existsUnique_internal domain rootCount p M u hu T)

end SpaceTimeOptimality.Optimality

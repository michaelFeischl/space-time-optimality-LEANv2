module
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellPolynomial

/-! Proof-only characterization of the chosen physical-cell polynomial. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

theorem oneDimFECellPolynomial_iff
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {p : {q : ℕ // 1 ≤ q}} {M : OneDimForestMesh domain rootCount}
    {u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain}
    {hu : u ∈ oneDimConformingFESpace domain rootCount p M}
    {T : {c : SpatialInterval // c ∈ M.cells}}
    {q : Polynomial.degreeLT ℝ (p.val + 1)} :
    q = oneDimFECellPolynomial domain rootCount p M u hu T ↔
      ∀ᵐ y ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.val.oneDimClosedCell),
        (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
         f y) = q.1.eval (y 0) := by
  let h := oneDimFE_cellPolynomial_existsUnique_internal domain rootCount p M u hu T
  change q = h.choose ↔ _
  constructor
  · intro hq
    rw [hq]
    exact h.choose_spec.left
  · intro hq
    exact h.unique hq h.choose_spec.left

end SpaceTimeOptimality.Optimality.Provider

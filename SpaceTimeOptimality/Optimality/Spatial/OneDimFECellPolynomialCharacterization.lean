module
public import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimFECellPolynomialCharacterization

/-! Complete all-candidate characterization of the physical-cell FE polynomial. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimFECellPolynomial_iff
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M)
    (T : {c : SpatialInterval // c ∈ M.cells})
    (q : Polynomial.degreeLT ℝ (p.val + 1)) :
    q = oneDimFECellPolynomial domain rootCount p M u hu T ↔
      ∀ᵐ y ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.val.oneDimClosedCell),
        (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
         f y) = q.1.eval (y 0) :=

by exact SpaceTimeOptimality.Optimality.Provider.oneDimFECellPolynomial_iff

end SpaceTimeOptimality.Optimality


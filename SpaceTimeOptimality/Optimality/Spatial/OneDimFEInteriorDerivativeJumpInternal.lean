module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellPolynomialCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimInteriorFaceOwner
public import Mathlib.Algebra.Polynomial.Derivative

/-! One-sided derivatives at an interior point of a one-dimensional spatial
mesh, using the physical-cell polynomials of the same finite element function.
The convention below takes the value from the left minus the value from the right. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Every interior face has a unique signed difference of the two actual
cell-polynomial derivative traces. The formula holds for all choices of
incident cells satisfying the left and right endpoint conditions. -/
theorem oneDimFE_interiorDerivativeJump_existsUnique
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, by decide⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M)
    (x : {y : ℝ // y ∈ M.interiorFaceCoordinates}) :
    ∃! J : ℝ, ∀ L R : {c : SpatialInterval // c ∈ M.cells},
      L.val.right = x.val → R.val.left = x.val →
      J = (oneDimFECellPolynomial domain rootCount p M u hu L).val.derivative.eval x.val -
        (oneDimFECellPolynomial domain rootCount p M u hu R).val.derivative.eval x.val := by
  obtain ⟨⟨l, r⟩, ⟨hl, hr, hlx, hrx⟩, huniq⟩ :=
    (oneDimInteriorFace_owner_existsUnique domain rootCount M x.val).mp x.property
  let left : {c : SpatialInterval // c ∈ M.cells} := ⟨l, hl⟩
  let right : {c : SpatialInterval // c ∈ M.cells} := ⟨r, hr⟩
  let trace (T : {c : SpatialInterval // c ∈ M.cells}) :=
    (oneDimFECellPolynomial domain rootCount p M u hu T).val.derivative.eval x.val
  refine ⟨trace left - trace right, ?_, ?_⟩
  · intro L R hL hR
    have heq := huniq (L.val, R.val) ⟨L.property, R.property, hL, hR⟩
    have hleft : L = left := Subtype.ext (congrArg Prod.fst heq)
    have hright : R = right := Subtype.ext (congrArg Prod.snd heq)
    subst L
    subst R
    rfl
  · intro J hJ
    exact hJ left right hlx hrx

end SpaceTimeOptimality.Optimality

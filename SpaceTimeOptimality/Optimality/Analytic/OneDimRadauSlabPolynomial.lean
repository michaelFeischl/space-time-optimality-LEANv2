module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpace
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeMesh
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Algebra
public import Mathlib.Algebra.Polynomial.Module.Basic

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The degree-`≤k` V-valued polynomial on actual slab `i`, with every
coefficient in the conforming degree-`p` space of that slab's spatial mesh. -/
def OneDimRadauSlabPolynomial
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin Q.time.slabCount)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) : Type :=
  {P : PolynomialModule ℝ
      (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) //
    (∀ m : ℕ, k.val < m → P.coeff m = 0) ∧
    (∀ m : ℕ,
      P.coeff m ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i))}

end SpaceTimeOptimality.Optimality

module
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestRHS

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

noncomputable def OneDimRadauDiscreteTestRHSProduct
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) : Type := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact {ψ0 : SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain //
    ψ0 ∈ oneDimConformingFESpaceL2 domain rootCount p
      (Q.spatial ⟨0, Q.time.slabCount_pos⟩)} ×
      OneDimRadauTestRHS domain rootCount tEnd Q p k

end SpaceTimeOptimality.Optimality

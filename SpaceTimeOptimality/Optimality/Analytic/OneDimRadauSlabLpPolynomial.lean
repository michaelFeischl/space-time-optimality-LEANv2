module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimOpenDomainBoundedInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Complete
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpace
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The actual slab `L²(V)` classes that admit a degree-bounded polynomial
representative valued in the actual slab FE space. -/
noncomputable def OneDimRadauSlabLpPolynomial
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin Q.time.slabCount)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) : Type := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact {v : Lp (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
        2 (volume.restrict (Q.time.slab i)) //
    ∃ P : PolynomialModule ℝ
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      (∀ m : ℕ, k.val < m → P.coeff m = 0) ∧
      (∀ t ∈ Q.time.slab i,
        PolynomialModule.eval t P ∈
          oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
      v = heatPolynomialModule_evalLp_Ioc_internal
        (Q.time.cut i.castSucc) (Q.time.cut i.succ)
        (Q.time.cut_strictMono i.castSucc_lt_succ) P}

end SpaceTimeOptimality.Optimality

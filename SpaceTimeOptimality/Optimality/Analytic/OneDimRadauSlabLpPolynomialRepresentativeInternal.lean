module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabLpPolynomial

/-! Unique polynomial representatives of actual one-dimensional slab `L²(V)` classes. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Every local finite-element-valued polynomial `L²(V)` class has exactly
one polynomial representative with the defining source degree and FE conditions. -/
theorem oneDimRadauSlabLpPolynomial_existsUnique_representative_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin Q.time.slabCount)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (v : OneDimRadauSlabLpPolynomial domain rootCount tEnd Q i p k) :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    ∃! P : PolynomialModule ℝ
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      (∀ m : ℕ, k.val < m → P.coeff m = 0) ∧
      (∀ t ∈ Q.time.slab i,
        PolynomialModule.eval t P ∈
          oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
      v.val = heatPolynomialModule_evalLp_Ioc_internal
        (Q.time.cut i.castSucc) (Q.time.cut i.succ)
        (Q.time.cut_strictMono i.castSucc_lt_succ) P) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  obtain ⟨P, hP⟩ := v.property
  refine ⟨P, hP, ?_⟩
  intro R hR
  apply heatPolynomialModule_evalLp_Ioc_injective_internal
    (Q.time.cut i.castSucc) (Q.time.cut i.succ)
    (Q.time.cut_strictMono i.castSucc_lt_succ)
  exact hR.2.2.symm.trans hP.2.2

end SpaceTimeOptimality.Optimality

module
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPiecewiseLpPolynomial
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedSpatialAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpace
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

noncomputable def OneDimRadauTestRHS
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) : Type := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact {v : Lp (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
        2 (volume.restrict (Ioo 0 tEnd.val)) //
    ∀ i : Fin Q.time.slabCount,
      ∃ P : PolynomialModule ℝ
          (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
        (∀ m : ℕ, k.val ≤ m → P.coeff m = 0) ∧
        (∀ t ∈ Q.time.slab i,
          PolynomialModule.eval t P ∈
            oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
        MemLp.toLp v
          ((Lp.memLp v).mono_measure (by
            change volume.restrict (Q.time.slab i) ≤
              volume.restrict (Ioo 0 tEnd.val)
            rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd Q.time i]
            exact heatTimeSlabMeasure_le_global_internal tEnd Q.time i)) =
          heatPolynomialModule_evalLp_Ioc_internal
            (Q.time.cut i.castSucc) (Q.time.cut i.succ)
            (Q.time.cut_strictMono i.castSucc_lt_succ) P ∧
        PolynomialModule.eval (Q.time.cut i.succ) P ∈
          oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i)}

end SpaceTimeOptimality.Optimality

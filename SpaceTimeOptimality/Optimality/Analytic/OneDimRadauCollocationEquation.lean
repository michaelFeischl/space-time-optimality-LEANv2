module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialInitialHTrace
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNode
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlab
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Gradient
public import SpaceTimeOptimality.Optimality.Analytic.SpatialVectorL2InnerProductSpaceInstance
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialL2Projection
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedSpatialAnchor

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The actual one-dimensional right-Radau collocation equations: projected
initial value, slab-FE tests at early nodes, and reduced-FE tests at right cuts.
Every local polynomial in the equation agrees with the unique continuous trial
representative on its closed slab, so no arbitrary Lp class is evaluated at a node. -/
noncomputable def oneDimRadauCollocationEquation
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k) : Prop := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact
    oneDimRadauTrialInitialHTrace domain rootCount tEnd Q p k u =
      oneDimSpatialL2Projection domain rootCount p
        (Q.spatial ⟨0, Q.time.slabCount_pos⟩) u₀ ∧
    ∀ i : Fin Q.time.slabCount,
      ∀ P : PolynomialModule ℝ
          (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
        (∀ m : ℕ, k.val < m → P.coeff m = 0) →
        (∀ t ∈ Q.time.slab i,
          PolynomialModule.eval t P ∈
            oneDimConformingFESpace domain rootCount p (Q.spatial i)) →
        (∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
          ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
            oneDimRadauTrialContinuousRepresentative
              domain rootCount tEnd Q p k u ⟨t, ht⟩ =
              PolynomialModule.eval t P) →
        (∀ a : Fin (k.val - 2 + 2),
          a ≠ Fin.last (k.val - 2 + 1) →
          ∀ v : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain,
            v ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i) →
            inner ℝ
                ((fderiv ℝ (fun t : ℝ => PolynomialModule.eval t P)
                    (Q.time.rightRadauNode i (k.val - 2) a) (1 : ℝ)).value.val)
                v.value.val +
              inner ℝ
                (SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
                  (PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) a) P))
                (SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain v) =
              inner ℝ
                (PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) a)
                  (heatTemporalProjectLoadOnSlab
                    ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
                    tEnd Q.time k.val load i).val)
                v.value.val) ∧
        (∀ v : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain,
          v ∈ oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) →
          inner ℝ
              ((fderiv ℝ (fun t : ℝ => PolynomialModule.eval t P)
                  (Q.time.cut i.succ) (1 : ℝ)).value.val)
              v.value.val +
            inner ℝ
              (SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
                (PolynomialModule.eval (Q.time.cut i.succ) P))
              (SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain v) =
            inner ℝ
              (PolynomialModule.eval (Q.time.cut i.succ)
                (heatTemporalProjectLoadOnSlab
                  ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
                  tEnd Q.time k.val load i).val)
              v.value.val)

end SpaceTimeOptimality.Optimality

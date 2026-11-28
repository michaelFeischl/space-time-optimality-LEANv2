module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationDifferenceInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauTwoNodeSelectedInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialZeroOfSlabInternal

/-! Uniqueness of the actual fixed-mesh 1D scheme for identical model data.
The two-stage specialization supplies the physical rule constructively. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- On every fixed mesh, two collocation solutions for the same data agree
if the physical right-Radau quadrature rules are supplied. -/
theorem oneDimRadauCollocation_eq_of_physical_rules
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (R : ∀ i : Fin Q.time.slabCount, HeatRightRadauRuleInternal (k.val - 2 + 2) (by omega)
      (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ))
    (hnodes : ∀ i, (R i).node = Q.time.rightRadauNode i (k.val - 2))
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val))) (u₀ : SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (u v : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (hu : oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ u)
    (hv : oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ v) : u = v := by
  apply oneDimRadauTrial_eq_of_slab_eq_internal domain rootCount tEnd Q p k u v (hu.1.trans hv.1.symm)
  exact fun i => oneDimRadauCollocation_eq_on_slab_of_eq_incoming
    domain rootCount tEnd Q p k i (R i) (hnodes i) load u₀ u v hu hv

/-- For temporal degree two, the installed 1D collocation equation has at
most one solution for every global L²(H) load and H initial value. -/
theorem oneDimRadauCollocation_eq_two
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q})
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val))) (u₀ : SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (u v : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p ⟨2, le_rfl⟩)
    (hu : oneDimRadauCollocationEquation domain rootCount tEnd Q p ⟨2, le_rfl⟩ load u₀ u)
    (hv : oneDimRadauCollocationEquation domain rootCount tEnd Q p ⟨2, le_rfl⟩ load u₀ v) : u = v :=
  oneDimRadauCollocation_eq_of_physical_rules domain rootCount tEnd Q p ⟨2, le_rfl⟩
    Q.time.rightRadauTwoNode_internal Q.time.rightRadauTwoNode_eq_selected load u₀ u v hu hv

end SpaceTimeOptimality.Optimality

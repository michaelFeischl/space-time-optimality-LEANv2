module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauLocalCollocationSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationOfLocalSolvesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationUniquenessInternal

/-! Fixed-mesh well-posedness from the actual selected physical quadrature.
The two-stage rule has a fully constructive instantiation. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimRadauCollocation_existsUnique_of_physical_rules
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (R : ∀ i : Fin Q.time.slabCount, HeatRightRadauRuleInternal (k.val - 2 + 2) (by omega)
      (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ))
    (hnodes : ∀ i, (R i).node = Q.time.rightRadauNode i (k.val - 2))
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :
    ∃! u, oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ u := by
  obtain ⟨u, hu⟩ := oneDimRadauCollocation_exists_of_local_solves domain rootCount tEnd Q p k load u₀
    (fun i => oneDimRadauLocalTestEquations_exists_of_physical_rule domain rootCount tEnd Q p k i (R i) (hnodes i) load)
  exact ⟨u, hu, fun v hv => oneDimRadauCollocation_eq_of_physical_rules domain rootCount tEnd Q p k
    R hnodes load u₀ v u hv hu⟩

/-- The actual degree-two scheme is well posed on every fixed one-dimensional
mesh for all model loads and initial H values. -/
theorem oneDimRadauCollocation_existsUnique_two
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q})
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :
    ∃! u, oneDimRadauCollocationEquation domain rootCount tEnd Q p ⟨2, le_rfl⟩ load u₀ u :=
  oneDimRadauCollocation_existsUnique_of_physical_rules domain rootCount tEnd Q p ⟨2, le_rfl⟩
    Q.time.rightRadauTwoNode_internal Q.time.rightRadauTwoNode_eq_selected load u₀

end SpaceTimeOptimality.Optimality

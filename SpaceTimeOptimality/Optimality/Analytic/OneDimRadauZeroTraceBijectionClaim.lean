module
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialInitialHTrace
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestRHS
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPiecewiseInterpolation
public import SpaceTimeOptimality.Optimality.Spatial.OneDimAdmissibleComparisonMesh

@[expose] public section
open TopologicalSpace MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

/-- The cited zero-initial-trace right-Radau bijection, as an unasserted source claim. -/
noncomputable def OneDimRadauZeroTraceBijectionClaim
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (k : {q : ℕ // 2 ≤ q})
    (p : {q : ℕ // 1 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd)
    (_hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀) :
    Prop :=
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let V := SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
  let Trial := OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q.val p k
  let D := OneDimRadauTestRHS domain rootCount tEnd Q.val p k
  let XZero := {u : Trial // oneDimRadauTrialInitialHTrace domain rootCount tEnd Q.val p k u = 0}
  let radau : Trial → Lp V 2 (volume.restrict (Ioo 0 tEnd.val)) := fun u =>
    let f := oneDimRadauTrialContinuousRepresentative
      domain rootCount tEnd Q.val p k u
    let slabInput :
        (i : Fin Q.val.time.slabCount) → ContinuousMap (Q.val.time.slab i) V :=
      fun i => f.comp ⟨fun t => ⟨t.val, by
        have ht : Q.val.time.cut i.castSucc < t.val ∧
            t.val ≤ Q.val.time.cut i.succ := t.property
        have hzero : (0 : ℝ) ≤ Q.val.time.cut i.castSucc := by
          rw [← Q.val.time.cut_zero]
          exact Q.val.time.cut_strictMono.monotone (Fin.zero_le _)
        have hlast : Q.val.time.cut i.succ ≤ tEnd.val := by
          rw [← Q.val.time.cut_last]
          exact Q.val.time.cut_strictMono.monotone (Fin.le_last _)
        exact ⟨le_trans hzero ht.1.le, le_trans ht.2 hlast⟩⟩,
        continuous_subtype_val.subtype_mk _⟩
    (Q.val.time.rightRadauPiecewiseInterpolation (k.val - 2) V slabInput).val
  (∀ u : XZero, ∃! d : D, d.val = radau u.val) ∧
    ∀ d : D, ∃! u : XZero, radau u.val = d.val

end SpaceTimeOptimality.Optimality

module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimAdmissibleComparisonMesh
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialGlobalLpIntersection
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestRHS
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPiecewiseInterpolation

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The paper's cited two-way image/RHS claim for the discontinuous Radau test
space, scoped to genuine generated-admissible one-dimensional meshes. -/
noncomputable def OneDimRadauTestRHSImageClaim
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
  ∀ w : Lp (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)),
    (∃ u : OneDimRadauTrialGlobalLpIntersection
        domain rootCount tEnd Q.val p k,
      ∃ f : ContinuousMap (Icc (0 : ℝ) tEnd.val)
          (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
        (∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
          ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
            f ⟨t, ht⟩ = (u.val.val : ℝ →
              SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t) ∧
        (let slabInput :
            (i : Fin Q.val.time.slabCount) →
              ContinuousMap (Q.val.time.slab i)
                (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :=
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
         w = (Q.val.time.rightRadauPiecewiseInterpolation
           (k.val - 2)
           (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
           slabInput).val)) ↔
      ∃ d : OneDimRadauTestRHS domain rootCount tEnd Q.val p k,
        d.val = w

end SpaceTimeOptimality.Optimality

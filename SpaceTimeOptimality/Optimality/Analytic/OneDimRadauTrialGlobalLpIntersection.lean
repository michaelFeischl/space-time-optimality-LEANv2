module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPiecewiseLpPolynomial

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The actual global piecewise-polynomial `L²(V)` classes admitting a
continuous `V`-valued representative on the closed time interval. -/
noncomputable def OneDimRadauTrialGlobalLpIntersection
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) : Type := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact {u : OneDimRadauPiecewiseLpPolynomial domain rootCount tEnd Q p k //
    ∃ f : ContinuousMap (Icc (0 : ℝ) tEnd.val)
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      ∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          f ⟨t, ht⟩ = (u.val : ℝ →
            SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t}

end SpaceTimeOptimality.Optimality

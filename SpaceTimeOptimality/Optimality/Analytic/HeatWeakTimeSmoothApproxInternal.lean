module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphCompleteInternal
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

public section

open TopologicalSpace MeasureTheory
open scoped Nat ContDiff

namespace SpaceTimeOptimality.Optimality

/-- Smooth compactly supported `V`-valued time functions are dense in the
actual `L²(0,T;V)` carrier. This is the value-side approximation
bridge; derivative convergence in the weak-time graph is separate. -/
theorem heatTimeL2V_dense_smoothCompactSupport_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    Dense {u : HeatTimeL2V n Ω tEnd |
      ∃ f : ℝ → SpatialH10 n Ω,
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from u) =ᵐ[
            volume.restrict (Set.Ioo 0 tEnd.val)] f ∧
        HasCompactSupport f ∧ ContDiff ℝ ∞ f} := by
  change Dense {u : Lp (SpatialH10 n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)) |
    ∃ f : ℝ → SpatialH10 n Ω,
      u =ᵐ[volume.restrict (Set.Ioo 0 tEnd.val)] f ∧
      HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  exact Lp.dense_hasCompactSupport_contDiff (p := 2)
    (μ := volume.restrict (Set.Ioo 0 tEnd.val)) (F := SpatialH10 n Ω) (by simp)

/-- Every member of the exact weak derivative pair graph has arbitrarily
close smooth compactly supported `V`-valued time representatives in its value
`L²(V)` component. This asserts no derivative approximation. -/
theorem heatWeakTimeDerivativePairs_value_smoothApprox_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : HeatTimeL2V n Ω tEnd,
      ∃ f : ℝ → SpatialH10 n Ω,
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from u) =ᵐ[
            volume.restrict (Set.Ioo 0 tEnd.val)] f ∧
        HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        dist p.val.1 u < ε := by
  obtain ⟨u, ⟨f, hf, hc, hs⟩, hdist⟩ :=
    (heatTimeL2V_dense_smoothCompactSupport_internal n Ω tEnd).exists_dist_lt
      p.val.1 hε
  exact ⟨u, f, hf, hc, hs, hdist⟩

end SpaceTimeOptimality.Optimality

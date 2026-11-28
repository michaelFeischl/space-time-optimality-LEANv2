module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2V
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The literal scalar-time test vector in the physical Bochner L²(V) space. -/

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A compactly supported scalar time test, multiplied by a fixed spatial
test, as an actual almost-everywhere `L²(0,T;V)` class. -/
noncomputable def heatTimeTestVectorInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (v : SpatialH10 n Ω) : HeatTimeL2V n Ω tEnd := by
  have hcont : Continuous (fun t : ℝ => f t • v) := hf.smul continuous_const
  have hcompact : HasCompactSupport (fun t : ℝ => f t • v) := hc.smul_right
  exact (hcont.memLp_of_hasCompactSupport hcompact).toLp _

end SpaceTimeOptimality.Optimality

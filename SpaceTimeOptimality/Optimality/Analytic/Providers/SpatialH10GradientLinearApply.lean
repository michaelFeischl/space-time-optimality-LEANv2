module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearMap
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradientLinearIff

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Provider for the nominal linear gradient's exact selected-gradient value. -/
theorem spatialH10GradientLinearApply
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {u : SpatialH10 n Ω} :
    (spatialH10GradientLinear n Ω) u = u.gradient n Ω := by
  let v : spatialH10ValueSubmodule n Ω := (spatialH10SubmoduleLinearEquiv n Ω) u
  have hv : v.val = u.value.val := by rfl
  have hmem : (v.val, u.gradient n Ω) ∈ spatialSmoothGraphClosure n Ω := by
    rw [hv]
    exact (SpatialH10.mem_graph_iff_eq_gradient n Ω u _).2 rfl
  exact ((spatialH10ValueSubmodule_mem_graph_iff_gradientLinear n Ω v _).mp hmem).symm

end SpaceTimeOptimality.Optimality.Provider

module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmodule
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueGradient
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleExistsUniqueGradient
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradient
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradientIff
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradientLinear
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradientLinearIff

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The explicit underlying-value conversion into the internal
value-domain subtype; its membership proof rewrites the reviewed carrier equality. -/
def spatialH10ValueSubmodule.toValueDomain
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : spatialH10ValueSubmodule n Ω) : SpatialH10ValueDomain n Ω :=
  ⟨u.val, by
    have hu := u.property
    change u.val ∈ (spatialH10ValueSubmodule n Ω : Set (SpatialL2 n Ω)) at hu
    rw [spatialH10ValueSubmodule_coe] at hu
    exact hu⟩

/-- The linear graph-gradient agrees with the unique-partner choice
after the explicit value-domain conversion. -/
theorem spatialH10ValueSubmodule_gradientLinear_eq_valueGradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : spatialH10ValueSubmodule n Ω) :
    (spatialH10ValueSubmodule.gradientLinear n Ω) u =
      (spatialH10ValueSubmodule.toValueDomain n Ω u).valueGradient n Ω := by
  have hmem : (u.val,
      (spatialH10ValueSubmodule.toValueDomain n Ω u).valueGradient n Ω) ∈
      spatialSmoothGraphClosure n Ω := by
    exact (SpatialH10ValueDomain.mem_graph_iff_eq_valueGradient n Ω
      (spatialH10ValueSubmodule.toValueDomain n Ω u) _).2 rfl
  exact ((spatialH10ValueSubmodule_mem_graph_iff_gradientLinear n Ω u _).mp hmem).symm

end SpaceTimeOptimality.Optimality

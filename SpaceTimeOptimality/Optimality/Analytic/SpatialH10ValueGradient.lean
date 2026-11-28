module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueDomainExistsUniqueGradient

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The unique vector `L²(Ω)` partner of an element of the internal
closed-graph value domain. This is not yet the completed source `H₀¹` gradient. -/
noncomputable def SpatialH10ValueDomain.valueGradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10ValueDomain n Ω) : SpatialVectorL2 n Ω :=
  Classical.choose (SpatialH10ValueDomain.existsUniqueGradient n Ω u)

/-- The selected internal value gradient is characterized exactly by membership
in the actual smooth graph closure. -/
theorem SpatialH10ValueDomain.mem_graph_iff_eq_valueGradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10ValueDomain n Ω)
    (g : SpatialVectorL2 n Ω) :
    (u.val, g) ∈ spatialSmoothGraphClosure n Ω ↔
      g = u.valueGradient n Ω := by
  constructor
  · intro hg
    exact (Classical.choose_spec
      (SpatialH10ValueDomain.existsUniqueGradient n Ω u)).2 g hg
  · intro hg
    subst g
    exact (Classical.choose_spec
      (SpatialH10ValueDomain.existsUniqueGradient n Ω u)).1

end SpaceTimeOptimality.Optimality

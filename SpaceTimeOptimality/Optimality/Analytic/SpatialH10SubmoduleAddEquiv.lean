module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10AddCommGroupInstance
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The same explicit equivalence, now additive for the sole transported
additive structure on the nominal wrapper. -/
noncomputable def spatialH10SubmoduleAddEquiv
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    SpatialH10 n Ω ≃+ spatialH10ValueSubmodule n Ω where
  toEquiv := spatialH10SubmoduleEquiv n Ω
  map_add' := by
    intro u v
    rfl

end SpaceTimeOptimality.Optimality

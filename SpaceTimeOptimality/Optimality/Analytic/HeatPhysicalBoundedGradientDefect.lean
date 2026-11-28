module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauBoundedDefectLp
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearMap
public import SpaceTimeOptimality.Optimality.Analytic.SpatialVectorL2NormedGroupInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialVectorL2NormedSpaceInstance

/-! The actual Radau defect of the physical gradient of a degree-bounded trial polynomial. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The source temporal residual field, on its complete degree-bounded carrier. -/
noncomputable def heatPhysicalSourceGradientDefectInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ)
    (s : Fin I.slabCount)
    (P : {q : PolynomialModule ℝ (SpatialH10 n Ω) // ∀ m, j + 2 < m → q.coeff m = 0}) :
    Lp (SpatialVectorL2 n Ω) 2 (volume.restrict (I.slab s)) :=
  I.radauSourcePolynomialDefectLpInternal s j
    ⟨PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) P.val, by
      intro m hm
      change (spatialH10GradientLinear n Ω) (P.val.coeff m) = 0
      rw [P.property m hm, map_zero]⟩

end SpaceTimeOptimality.Optimality

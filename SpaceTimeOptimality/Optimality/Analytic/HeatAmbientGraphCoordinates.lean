module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualNormedGroupInstance
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The ambient Hilbert product of derivative, value and initial-trace coordinates.
Arbitrary product members need not be compatible coordinates of a source trial. -/

@[expose] public section

open TopologicalSpace Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
  [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
  (T : {t : ℝ // 0<t})

/-- The derivative, value and initial trace in the squared-sum product. -/
@[reducible] def HeatAmbientGraphCoordinatesInternal :=
  WithLp 2 (WithLp 2 (Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) ×
    Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val))) × SpatialL2 n Ω)

end SpaceTimeOptimality.Optimality

module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFaceMeasure
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

noncomputable def oneDimSlabFaceMeasure
    {tEnd : {T : ℝ // 0 < T}}
    (P : TimePartition tEnd) (i : Fin P.slabCount) (x : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin 1)) :=
  (volume.restrict (P.slab i)).prod (oneDimFaceMeasure x)

end SpaceTimeOptimality.Optimality

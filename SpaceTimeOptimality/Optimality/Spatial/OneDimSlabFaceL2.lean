module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSlabFaceMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

def oneDimSlabFaceL2
    {tEnd : {T : ℝ // 0 < T}}
    (P : TimePartition tEnd) (i : Fin P.slabCount) (x : ℝ) : Type :=
  Lp ℝ 2 (oneDimSlabFaceMeasure P i x)

end SpaceTimeOptimality.Optimality

module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSlabFaceL2

/-! A one-dimensional interior face is a single point of unit mass.
The time jump and its lift to the physical slab-face product have the same norm. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem oneDimSlabFaceMeasure_fst
    {tEnd : {T : ℝ // 0 < T}} (P : TimePartition tEnd) (i : Fin P.slabCount) (x : ℝ) :
    MeasurePreserving Prod.fst (oneDimSlabFaceMeasure P i x) (volume.restrict (P.slab i)) := by
  unfold oneDimSlabFaceMeasure oneDimFaceMeasure
  exact measurePreserving_fst

/-- Lift a scalar time trace to its actual space-time point face. -/
noncomputable def oneDimFaceTimeL2IsometryInternal
    {tEnd : {T : ℝ // 0 < T}} (P : TimePartition tEnd) (i : Fin P.slabCount) (x : ℝ) :
    Lp ℝ 2 (volume.restrict (P.slab i)) →ₗᵢ[ℝ] Lp ℝ 2 (oneDimSlabFaceMeasure P i x) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (oneDimSlabFaceMeasure_fst P i x)

/-- The lifted class evaluates to the time trace almost everywhere for the
actual product of time Lebesgue measure and the unit face measure. -/
theorem oneDimFaceTimeL2IsometryInternal_ae
    {tEnd : {T : ℝ // 0 < T}} (P : TimePartition tEnd) (i : Fin P.slabCount) (x : ℝ)
    (f : Lp ℝ 2 (volume.restrict (P.slab i))) :
    (oneDimFaceTimeL2IsometryInternal P i x f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[oneDimSlabFaceMeasure P i x] fun z => f z.1 :=
  Lp.coeFn_compMeasurePreserving f (oneDimSlabFaceMeasure_fst P i x)

end SpaceTimeOptimality.Optimality

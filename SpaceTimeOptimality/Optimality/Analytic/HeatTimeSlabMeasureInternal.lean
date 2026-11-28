module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Restriction of the global heat time measure to an actual partition slab
-/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The open interior of an actual partition slab carries no more Lebesgue
measure than the global open time interval. -/
theorem heatTimeSlabMeasure_le_global_internal
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (i : Fin P.slabCount) :
    volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ)) ≤
      volume.restrict (Ioo 0 tEnd.val) := by
  conv_rhs => rw [restrict_Ioo_eq_restrict_Ioc]
  apply Measure.restrict_mono_set
  intro t ht
  have hzero : (0 : ℝ) ≤ P.cut i.castSucc := by
    rw [← P.cut_zero]
    exact P.cut_strictMono.monotone (Fin.zero_le _)
  have hlast : P.cut i.succ ≤ tEnd.val := by
    rw [← P.cut_last]
    exact P.cut_strictMono.monotone (Fin.le_last _)
  exact ⟨lt_of_le_of_lt hzero ht.1, le_trans ht.2.le hlast⟩

/-- The source half-open slab and its open interior define the same
Lebesgue restricted measure. -/
theorem heatTimeSlabMeasure_Ioo_eq_Ioc_internal
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (i : Fin P.slabCount) :
    volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ)) =
      volume.restrict (P.slab i) := by
  rw [TimePartition.slab, restrict_Ioo_eq_restrict_Ioc]

end SpaceTimeOptimality.Optimality

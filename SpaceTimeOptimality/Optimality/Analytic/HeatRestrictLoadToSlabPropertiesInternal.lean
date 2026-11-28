module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRestrictLoadToSlab

/-!
# Representative-safe restriction of the heat load
-/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The restricted `Lp` class equals the original class almost everywhere
on the actual slab measure. -/
theorem heatRestrictLoadToSlab_ae
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (i : Fin P.slabCount) :
    (heatRestrictLoadToSlab n Ω tEnd P f i : ℝ → SpatialL2 n Ω) =ᵐ[
      volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ))] f := by
  exact MemLp.coeFn_toLp
    ((Lp.memLp f).mono_measure
      (heatTimeSlabMeasure_le_global_internal tEnd P i))

/-- Restriction is independent of the representative used for the global
`Lp` class. -/
theorem heatRestrictLoadToSlab_eq_toLp_of_ae
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (i : Fin P.slabCount)
    (g : ℝ → SpatialL2 n Ω)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 tEnd.val)))
    (hgf : g =ᵐ[volume.restrict (Ioo 0 tEnd.val)] f) :
    heatRestrictLoadToSlab n Ω tEnd P f i =
      MemLp.toLp g
        (hg.mono_measure (heatTimeSlabMeasure_le_global_internal tEnd P i)) := by
  apply (MemLp.toLp_eq_toLp_iff _ _).2
  exact hgf.filter_mono
    (ae_mono (heatTimeSlabMeasure_le_global_internal tEnd P i)) |>.symm

end SpaceTimeOptimality.Optimality

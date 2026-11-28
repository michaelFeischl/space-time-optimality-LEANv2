module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal

/-! A global time `L²` class is determined by its restrictions to all actual slabs. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Equality of the canonical `Lp` restrictions on every actual time slab
determines a global `L²(0,T)` class. -/
theorem heatTimeLp_actualSlab_restrictions_injective_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (f g : Lp E 2 (volume.restrict (Ioo 0 tEnd.val)))
    (h : ∀ i : Fin P.slabCount,
      let hle : volume.restrict (P.slab i) ≤
          volume.restrict (Ioo 0 tEnd.val) := by
        rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i]
        exact heatTimeSlabMeasure_le_global_internal tEnd P i
      ((Lp.memLp f).mono_measure hle).toLp f =
        ((Lp.memLp g).mono_measure hle).toLp g) : f = g := by
  apply Lp.ext
  have hlocal : ∀ i : Fin P.slabCount,
      (f : ℝ → E) =ᵐ[volume.restrict (P.slab i)] (g : ℝ → E) := by
    intro i
    let hle : volume.restrict (P.slab i) ≤
        volume.restrict (Ioo 0 tEnd.val) := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i]
      exact heatTimeSlabMeasure_le_global_internal tEnd P i
    exact (MemLp.toLp_eq_toLp_iff
      ((Lp.memLp f).mono_measure hle)
      ((Lp.memLp g).mono_measure hle)).mp (h i)
  have hcover : (⋃ i : Fin P.slabCount, P.slab i) = Ioc 0 tEnd.val :=
    P.iUnion_slab_eq_Ioc
  have hglobal : (f : ℝ → E) =ᵐ[volume.restrict (Ioc 0 tEnd.val)] (g : ℝ → E) := by
    rw [← hcover]
    exact (ae_eq_restrict_iUnion_iff (μ := volume) P.slab f g).mpr hlocal
  rwa [← restrict_Ioo_eq_restrict_Ioc] at hglobal

end SpaceTimeOptimality.Optimality

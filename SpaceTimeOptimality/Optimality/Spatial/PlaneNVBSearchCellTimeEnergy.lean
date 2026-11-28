module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal

/-! The squared time energy of the image of a global field on one actual partition slab. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Squared `L²` time norm, on an actual half-open partition slab, of the
image under a supplied continuous linear map of the actual global field
restricted to that slab. -/
noncomputable def planeNVBSearchCellTimeEnergyInternal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : {t : ℝ // 0<t}} (K : TimePartition T) (s : Fin K.slabCount)
    (L : E →L[ℝ] F) (g : Lp E 2 (volume.restrict (Ioo 0 T.val))) : NNReal :=
  let hμ : volume.restrict (K.slab s) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T K s]
    exact heatTimeSlabMeasure_le_global_internal T K s
  ⟨‖L.compLp (((Lp.memLp g).mono_measure hμ).toLp g)‖^2,sq_nonneg _⟩

end SpaceTimeOptimality.Optimality

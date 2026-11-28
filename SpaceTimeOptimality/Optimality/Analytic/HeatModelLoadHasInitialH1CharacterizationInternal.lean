module

public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1
public import SpaceTimeOptimality.Optimality.Analytic.HeatSlabWeakLoadDerivativeInternal

/-! The weak model load assumption supplies the closed-slab FTC witnesses
in the dual for every initial slab and every physical subinterval. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
  [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
  (tEnd : {t : ℝ // 0 < t}) (P₀ : TimePartition tEnd)
  (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))

/-- Initial-slab weak H¹ of the actual load is equivalent to having a
Bochner FTC representative on every original closed time interval. -/
theorem heatModelLoadHasInitialH1_iff_ftc_internal :
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    HeatModelLoadHasInitialH1 n Ω tEnd P₀ f ↔
      ∀ i : Fin P₀.slabCount, ∃ g, HasSlabLoadDerivativeInternal
        (fun t => spatialGelfandPivotCLMInternal n Ω (f t))
        (P₀.cut i.castSucc) (P₀.cut i.succ) g := by
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  unfold HeatModelLoadHasInitialH1
  apply forall_congr'
  intro i
  apply exists_congr
  intro g
  have hf := ((spatialGelfandPivotCLMInternal n Ω).comp_memLp f).mono_measure
    (heatTimeSlabMeasure_le_global_internal tEnd P₀ i)
  exact (hasSlabLoadDerivative_iff_weak_internal (P₀.cut_strictMono i.castSucc_lt_succ) hf g).symm

/-- Any physical child of any initial slab has exactly one dual L²
derivative of the source load, in all admissible spatial dimensions. -/
theorem HeatModelLoadHasInitialH1.existsUnique_derivative_on_subinterval
    (h : HeatModelLoadHasInitialH1 n Ω tEnd P₀ f) (i : Fin P₀.slabCount)
    {a b : ℝ} (ha : P₀.cut i.castSucc ≤ a) (hab : a < b) (hb : b ≤ P₀.cut i.succ) :
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    ∃! g, HasSlabLoadDerivativeInternal (fun t => spatialGelfandPivotCLMInternal n Ω (f t)) a b g := by
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  obtain ⟨g,hg⟩ := (heatModelLoadHasInitialH1_iff_ftc_internal n Ω tEnd P₀ f).mp h i
  exact hg.existsUnique_on_subinterval ha hab hb

end SpaceTimeOptimality.Optimality

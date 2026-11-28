module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpatialGradientCLM

public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1CharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDataOscillationInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearMap
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionInternal

/-! Genuine local temporal polynomial moments and practical defect in any
spatial dimension, including the plane. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem heatSpatialGradientCLM_apply_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : SpatialH10 n Ω) :
    heatSpatialGradientCLM_internal n Ω u = SpatialH10.gradient n Ω u :=
  spatialH10GradientLinear_apply n Ω u

variable {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
  [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
  {tEnd : {t : ℝ // 0 < t}}
  (P : TimePartition tEnd) (k : {q : ℕ // 2 ≤ q})
  (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (hload : HeatModelLoadHasInitialH1 n Ω tEnd P f)

include hload in
/-- Genuine degree-k moments of the trial on an initial-slab subinterval and
the exact gradient-projection plus derivative-oscillation price. -/
theorem heatPracticalTimeSearchData_exists_internal
    {a b : ℝ} (hab : a < b) (i : Fin P.slabCount)
    (ha : P.cut i.castSucc ≤ a) (hb : b ≤ P.cut i.succ) :
    letI : InnerProductSpace ℝ (SpatialH10Dual n Ω) := spatialH10DualRieszInnerInternal n Ω
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    let hμ : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo 0 tEnd.val) :=
      (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)).trans
        (heatTimeSlabMeasure_le_global_internal tEnd P i)
    let uI := ((Lp.memLp u).mono_measure hμ).toLp u
    let grad := (heatSpatialGradientCLM_internal n Ω).compLp uI
    let proj := heatHilbertSlabPolynomialProjection_internal (k.val-1) a b hab
    ∃! r : (Fin (k.val+1) → SpatialH10 n Ω) × NNReal,
      (∀ d, inner ℝ (uI - heatHilbertSlabPolynomialEvalLp_internal k.val a b r.1)
          (heatHilbertSlabPolynomialEvalLp_internal k.val a b d) = 0) ∧
      (∀ g, HasSlabLoadDerivativeInternal
          (fun t => spatialGelfandPivotCLMInternal n Ω (f t)) a b g →
        (r.2 : ℝ) = ‖grad - proj grad‖^2 +
          heatSlabDataOscillationInternal (k.val-2) a b hab g) := by
  let : InnerProductSpace ℝ (SpatialH10Dual n Ω) := spatialH10DualRieszInnerInternal n Ω
  let : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  intro hμ uI grad proj
  have hproj := heatHilbertSlabPolynomialProjection_existsUnique_internal k.val a b hab uI
  have hd := HeatModelLoadHasInitialH1.existsUnique_derivative_on_subinterval _ _ _ _ _ hload i ha hab hb
  let g := hd.choose
  let score : NNReal := ⟨‖grad-proj grad‖^2 + heatSlabDataOscillationInternal (k.val-2) a b hab g,
    add_nonneg (sq_nonneg _) (heatSlabDataOscillationInternal_nonneg ..)⟩
  refine ⟨(hproj.choose,score),⟨hproj.choose_spec.1,?_⟩,?_⟩
  · intro w hw
    have he : w = g := hd.choose_spec.2 w hw
    exact he.symm ▸ (show (score : ℝ) = _ from rfl)
  · rintro ⟨c,s⟩ ⟨hc,hs⟩
    apply Prod.ext
    · exact hproj.choose_spec.2 c hc
    · exact Subtype.ext (hs g hd.choose_spec.1)

end SpaceTimeOptimality.Optimality

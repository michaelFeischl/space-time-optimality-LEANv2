module

public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1CharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDataOscillationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal

/-! The degree-k time projection b_I and practical time score L_F(I) on any
positive candidate contained in an initial slab. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {tEnd : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
  (P : TimePartition tEnd) (k : {q : ℕ // 2 ≤ q})
  (u : Lp (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (hload : HeatModelLoadHasInitialH1 ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd P f)

include hload in
/-- Existence of the actual polynomial moments and the local time price on an
initial-slab subinterval. The FE solution is passed as its global L²(V) class.
The local data contribution is independent of the weak derivative witness. -/
theorem oneDimTemporalSearchData_exists_internal
    {a b : ℝ} (hab : a < b) (i : Fin P.slabCount) (ha : P.cut i.castSucc ≤ a) (hb : b ≤ P.cut i.succ) :
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) :=
      spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let hμ : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo 0 tEnd.val) :=
      (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)).trans (heatTimeSlabMeasure_le_global_internal tEnd P i)
    let uI := ((Lp.memLp u).mono_measure hμ).toLp u
    let grad := (oneDimGradientCLM_internal domain).compLp uI
    let proj := heatHilbertSlabPolynomialProjection_internal (k.val-1) a b hab
    ∃! r : (Fin (k.val+1) → SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) × NNReal,
      (∀ d, inner ℝ (uI - heatHilbertSlabPolynomialEvalLp_internal k.val a b r.1) (heatHilbertSlabPolynomialEvalLp_internal k.val a b d) = 0) ∧
      (∀ g, HasSlabLoadDerivativeInternal (fun t => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (f t)) a b g →
        (r.2 : ℝ) = ‖grad - proj grad‖^2 + heatSlabDataOscillationInternal (k.val-2) a b hab g) := by
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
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

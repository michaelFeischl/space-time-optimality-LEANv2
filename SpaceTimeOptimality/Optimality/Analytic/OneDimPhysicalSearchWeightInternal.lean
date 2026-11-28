module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchCellPolynomialProjectorsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellL2RestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellContainment
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismResidualInternal

/-! Physical interval coarsening errors on a fine time slab, measured on arbitrary
forest cells, including cells already internal to the fine mesh. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

namespace SpatialInterval

theorem searchCell_measure_le_internal (domain T : SpatialInterval)
    (hT : T.oneDimClosedCell ⊆ domain.oneDimClosedCell) :
    volume.restrict T.oneDimClosedCell ≤
      volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
  change volume.restrict T.oneDimClosedCell ≤ volume.restrict {x : EuclideanSpace ℝ (Fin 1) | domain.left < x 0 ∧ x 0 < domain.right}
  rw [Measure.restrict_congr_set (oneDimFE_openCell_ae_eq_closedCell domain)]
  exact Measure.restrict_mono_set volume hT

/-- Restrict from the open domain to a possibly internal spatial forest cell. -/
noncomputable def searchCellRestrictionInternal (domain T : SpatialInterval)
    (hT : T.oneDimClosedCell ⊆ domain.oneDimClosedCell) :
    SpatialL2 ⟨1,by decide⟩ domain.openDomain →L[ℝ] Lp ℝ 2 (volume.restrict T.oneDimClosedCell) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa only [one_smul] using domain.searchCell_measure_le_internal T hT)

theorem searchCellRestrictionInternal_ae (domain T : SpatialInterval)
    (hT : T.oneDimClosedCell ⊆ domain.oneDimClosedCell) (f : SpatialL2 ⟨1,by decide⟩ domain.openDomain) :
    ⇑(domain.searchCellRestrictionInternal T hT f) =ᵐ[volume.restrict T.oneDimClosedCell]
      (show Lp ℝ 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) from f) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) _ _

end SpatialInterval

/-- The single physical gradient coordinate preserves the Euclidean fiber norm. -/
theorem oneDimSearch_gradient_coordinate_norm_internal (y : EuclideanSpace ℝ (Fin 1)) :
    ‖y 0‖ = ‖y‖ := by simp [PiLp.norm_eq_of_L2,Real.sqrt_sq_eq_abs]

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (F : OneDimSpaceTimeMesh domain roots tEnd) (p : {n : ℕ // 1 ≤ n}) (k : {n : ℕ // 2 ≤ n})

/-- The gradient and load projection defects on a supported physical interval. -/
noncomputable def oneDimSupportedPhysicalSearchWeightInternal
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd F p k)
    (load : Lp (SpatialL2 ⟨1,by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (j : Fin F.time.slabCount) (T : SpatialInterval) (hT : T.oneDimClosedCell ⊆ domain.oneDimClosedCell) : NNReal := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let R := domain.searchCellRestrictionInternal T hT
  let C := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 => ℝ) 0
  let G (t : ℝ) := R (C.compLp (oneDimGradientCLM_internal domain (u.val.val t)))
  let f (t : ℝ) := R (load t)
  let D := T.searchCellProjectorInternal p.val true
  let P := T.searchCellProjectorInternal p.val false
  let err (t : ℝ) := ‖G t - D (G t)‖^2 + (volume T.oneDimClosedCell).toReal^2 * ‖f t - P (f t)‖^2
  exact ⟨∫ t in F.time.slab j, err t, integral_nonneg fun t => add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))⟩

/-- The actual fine-slab error e_J(T), extended by zero off the physical forest domain. -/
noncomputable def oneDimPhysicalSearchWeightInternal
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd F p k)
    (load : Lp (SpatialL2 ⟨1,by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (j : Fin F.time.slabCount) (T : SpatialInterval) : NNReal := by
  classical
  exact if hT : T.oneDimClosedCell ⊆ domain.oneDimClosedCell then
    oneDimSupportedPhysicalSearchWeightInternal F p k u load j T hT else 0

/-- On every contained cell both physical errors are integrable and their separate
prism integrals give the fine-slab score. This holds for any trial, including the selected solve. -/
theorem oneDimPhysicalSearchWeightInternal_eq (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd F p k)
    (load : Lp (SpatialL2 ⟨1,by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (j : Fin F.time.slabCount) (T : SpatialInterval) (hT : T.oneDimClosedCell ⊆ domain.oneDimClosedCell) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let R := domain.searchCellRestrictionInternal T hT
    let C := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 => ℝ) 0
    let G (t : ℝ) := R (C.compLp (oneDimGradientCLM_internal domain (u.val.val t)))
    let f (t : ℝ) := R (load t)
    let gErr (t : ℝ) := ‖G t - T.searchCellProjectorInternal p.val true (G t)‖^2
    let fErr (t : ℝ) := ‖f t - T.searchCellProjectorInternal p.val false (f t)‖^2
    IntegrableOn gErr (F.time.slab j) ∧ IntegrableOn fErr (F.time.slab j) ∧
      (oneDimPhysicalSearchWeightInternal F p k u load j T : ℝ) =
        (∫ t in F.time.slab j, gErr t) + (volume T.oneDimClosedCell).toReal^2 * ∫ t in F.time.slab j, fErr t := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro R C G f gErr fErr
  have hmeas : volume.restrict (F.time.slab j) ≤ volume.restrict (Ioo 0 tEnd.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd F.time j]
    exact heatTimeSlabMeasure_le_global_internal tEnd F.time j
  have hG : MemLp G 2 (volume.restrict (F.time.slab j)) :=
    ((R.comp ((C.compLpL 2 _).comp (oneDimGradientCLM_internal domain))).comp_memLp u.val.val).mono_measure hmeas
  have hf : MemLp f 2 (volume.restrict (F.time.slab j)) := (R.comp_memLp load).mono_measure hmeas
  have hgI : IntegrableOn gErr (F.time.slab j) :=
    (hG.sub ((T.searchCellProjectorInternal p.val true).comp_memLp' hG)).integrable_norm_pow (p := 2) (by decide)
  have hfI : IntegrableOn fErr (F.time.slab j) :=
    (hf.sub ((T.searchCellProjectorInternal p.val false).comp_memLp' hf)).integrable_norm_pow (p := 2) (by decide)
  refine ⟨hgI,hfI,?_⟩
  have hs : oneDimPhysicalSearchWeightInternal F p k u load j T =
      oneDimSupportedPhysicalSearchWeightInternal F p k u load j T hT := dif_pos hT
  rw [hs]
  change (∫ t in F.time.slab j, gErr t + (volume T.oneDimClosedCell).toReal^2 * fErr t) = _
  rw [integral_add hgI (hfI.const_mul _),integral_const_mul]

end SpaceTimeOptimality.Optimality

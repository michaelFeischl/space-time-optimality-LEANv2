module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalSearchWeightInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSubcellEnergyPartitionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshProperties

/-! Restriction and best approximation for the actual value and gradient
polynomial projectors on physical midpoint children. -/

public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality.SpatialInterval

theorem midpointChild_closed_subset_internal (T : SpatialInterval) (s : Bool) :
    (T.midpointChild s).oneDimClosedCell ⊆ T.oneDimClosedCell :=
  (oneDimClosedCell_subset_iff_endpoints ..).mpr (T.midpointChild_inside s)

theorem searchCellProjector_restricted_error_le_internal (T J : SpatialInterval)
    (hJ : J.oneDimClosedCell ⊆ T.oneDimClosedCell) (p : ℕ) (d : Bool)
    (g : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) :
    let R := oneDimSubcellL2RestrictionInternal T J hJ
    ‖R g-J.searchCellProjectorInternal p d (R g)‖ ≤ ‖R (g-T.searchCellProjectorInternal p d g)‖ := by
  intro R
  obtain ⟨q,hq⟩ := (T.searchCellProjectorInternal_spec p d g).1
  have hpoly : R (T.searchCellPolynomialMapInternal p d q) = J.searchCellPolynomialMapInternal p d q := by
    apply Lp.ext
    apply (oneDimSubcellL2RestrictionInternal_ae T J hJ _).trans
    have hμ := ae_mono (Measure.restrict_mono_set volume hJ)
    cases d
    · exact ((T.searchCellPolynomialMapInternal_value_ae p q).filter_mono hμ).trans
        (J.searchCellPolynomialMapInternal_value_ae p q).symm
    · exact ((T.searchCellPolynomialMapInternal_gradient_ae p q).filter_mono hμ).trans
        (J.searchCellPolynomialMapInternal_gradient_ae p q).symm
  rw [map_sub,← hq,hpoly]
  exact J.searchCellProjector_error_le_internal p d (R g) q

private theorem norm_sq_cell (T : SpatialInterval) (g : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) :
    ‖g‖^2=∫ x in T.oneDimClosedCell, (g x)^2 := by
  rw [← real_inner_self_eq_norm_sq g,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem midpointChild_restriction_energy_internal (T : SpatialInterval) (g : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) :
    let R := fun s => oneDimSubcellL2RestrictionInternal T (T.midpointChild s) (T.midpointChild_closed_subset_internal s)
    ‖R false g‖^2 + ‖R true g‖^2 = ‖g‖^2 := by
  intro R
  have hr s : ‖R s g‖^2=∫ x in (T.midpointChild s).oneDimClosedCell, (g x)^2 := by
    rw [norm_sq_cell]
    apply integral_congr_ae
    exact (oneDimSubcellL2RestrictionInternal_ae T _ _ g).mono (fun _ h => congrArg (fun z : ℝ => z^2) h)
  have hu : (T.midpointChild false).oneDimClosedCell ∪ (T.midpointChild true).oneDimClosedCell=T.oneDimClosedCell :=
    congrArg (Set.preimage (fun x : EuclideanSpace ℝ (Fin 1) => x 0)) T.midpointChild_Icc_union
  have hdis : AEDisjoint volume (T.midpointChild false).oneDimClosedCell (T.midpointChild true).oneDimClosedCell := by
    apply measure_mono_null _ (oneDimFE_endpoint_volume_zero ((T.left+T.right)/2))
    intro x hx
    exact le_antisymm hx.1.2 hx.2.1
  have hint : IntegrableOn (fun x => (g x)^2) T.oneDimClosedCell := by
    change Integrable (fun x => (g x)^2) (volume.restrict T.oneDimClosedCell)
    simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using L2.integrable_inner (𝕜:=ℝ) g g
  rw [hr,hr,norm_sq_cell,← setIntegral_union₀ hdis (T.midpointChild true).oneDimClosedCell_measurableSet.nullMeasurableSet
    (hint.mono_set (T.midpointChild_closed_subset_internal false)) (hint.mono_set (T.midpointChild_closed_subset_internal true)),hu]

/-- Independent child best errors for either genuine spatial projection
have sum of squares at most the parent best error squared. -/
theorem searchCellProjector_midpoint_error_internal (T : SpatialInterval)
    (p : ℕ) (d : Bool) (g : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) :
    let R := fun s => oneDimSubcellL2RestrictionInternal T (T.midpointChild s) (T.midpointChild_closed_subset_internal s)
    let err := fun s => ‖R s g-(T.midpointChild s).searchCellProjectorInternal p d (R s g)‖^2
    err false+err true ≤ ‖g-T.searchCellProjectorInternal p d g‖^2 := by
  intro R err
  rw [← T.midpointChild_restriction_energy_internal (g-T.searchCellProjectorInternal p d g)]
  apply add_le_add <;> exact pow_le_pow_left₀ (norm_nonneg _)
    (T.searchCellProjector_restricted_error_le_internal _ _ p d g) 2

end SpaceTimeOptimality.Optimality.SpatialInterval

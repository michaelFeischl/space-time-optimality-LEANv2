module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalAreaInternal
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildPartition

/-! Exact restriction of physical L² energy to the two NVB children. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem searchCell_child_measure_subset_internal (B : TwoDimNVBTriangle) (d : Bool) :
    volume.restrict (B.selectedChild d).triangle.closedInterior≤volume.restrict B.triangle.closedInterior := by
  apply Measure.restrict_mono_set
  rw [B.closedInterior_eq_children_union]
  cases d
  · exact subset_union_left
  · exact subset_union_right

theorem searchCell_volume_split_internal (B : TwoDimNVBTriangle) :
    volume.restrict B.triangle.closedInterior=volume.restrict (B.selectedChild false).triangle.closedInterior+
      volume.restrict (B.selectedChild true).triangle.closedInterior := by
  let A := (B.selectedChild false).triangle.closedInterior
  let C := (B.selectedChild true).triangle.closedInterior
  have hT : B.triangle.closedInterior=A∪C := B.closedInterior_eq_children_union
  have ha : volume A≠⊤ := (B.selectedChild false).triangle.isCompact_closedInterior.measure_ne_top
  have hc : volume C≠⊤ := (B.selectedChild true).triangle.isCompact_closedInterior.measure_ne_top
  have hm : MeasurableSet C := (B.selectedChild true).triangle.isClosed_closedInterior.measurableSet
  have h := measureReal_union_add_inter hm ha hc
  have hA : volume.real A=volume.real B.triangle.closedInterior/2 := B.area_selectedChild_internal false
  have hC : volume.real C=volume.real B.triangle.closedInterior/2 := B.area_selectedChild_internal true
  rw [← hT,hA,hC] at h
  have h0 : volume.real (A∩C)=0 := by linarith
  have hd : AEDisjoint volume A C := (measureReal_eq_zero_iff (ne_top_of_le_ne_top ha (measure_mono inter_subset_left))).mp h0
  rw [hT]
  exact Measure.restrict_union₀ hd hm.nullMeasurableSet

theorem searchCell_restricted_energy_internal (B : TwoDimNVBTriangle)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Lp E 2 (volume.restrict B.triangle.closedInterior)) :
    let R := fun d => planeNVBSearchCellRestrictLpInternal (B.searchCell_child_measure_subset_internal d) E
    ‖R false g‖^2+‖R true g‖^2=‖g‖^2 := by
  intro R
  let μ := fun d => volume.restrict (B.selectedChild d).triangle.closedInterior
  have h (d : Bool) : ‖R d g‖^2=∫ x,‖g x‖^2 ∂μ d := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [planeNVBSearchCellRestrictLp_ae_internal (B.searchCell_child_measure_subset_internal d) g] with x hx
    change inner ℝ (R d g x) (R d g x)=_
    rw [show R d g x=g x from hx,real_inner_self_eq_norm_sq]
  have hg : ‖g‖^2=∫ x,‖g x‖^2 ∂volume.restrict B.triangle.closedInterior := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)
  have hi (d) : Integrable (fun x => ‖g x‖^2) (μ d) :=
    ((Lp.memLp g).mono_measure (B.searchCell_child_measure_subset_internal d)).integrable_norm_pow (p:=2) (by decide)
  rw [h,h,hg,← integral_add_measure (hi false) (hi true)]
  exact congrArg (fun ν => ∫ x,‖g x‖^2 ∂ν) B.searchCell_volume_split_internal.symm

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

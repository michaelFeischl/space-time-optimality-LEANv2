module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellInactiveDataInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForcingPolynomialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellIntegratedBestInternal

/-! The price omitted on one fine slab and one inactive spatial cell is
controlled by the true fine residual on that exact subprism. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem restrict_polynomial_range (B C : TwoDimNVBTriangle)
    (h : C.triangle.closedInterior⊆B.triangle.closedInterior) (p : ℕ)
    {v : Lp ℝ 2 (volume.restrict B.triangle.closedInterior)}
    (hv : v∈(B.searchPolynomialMapInternal p).range) :
    planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume h) ℝ v∈
      (C.searchPolynomialMapInternal p).range := by
  obtain ⟨q,rfl⟩ := hv
  refine ⟨q,Lp.ext ?_⟩
  exact (C.searchPolynomialMap_ae_internal p q).trans
    (((B.searchPolynomialMap_ae_internal p q).filter_mono (ae_mono (Measure.restrict_mono_set volume h))).symm.trans
      (planeNVBSearchCellRestrictLp_ae_internal _ _).symm)

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n m : PlaneNVBNode r) (hm : m∈(M i).val.leafNodes)
    (h : (a.nodeTriangle n).triangle.closedInterior⊆(a.nodeTriangle m).triangle.closedInterior)

theorem planeNVBSearchCellPrice_omitted_le_residual_internal
    (hinactive : ¬ PlaneNVBTree.isInternalAt ((M i).val.refinement n.root) n.path) :
    let Q := planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume h) ℝ
    let w := planeNVBPrismVolumeResidualInternal I M j p x hx f i m hm
    (planeNVBSearchCellPriceInternal I M j p x hx f I i n : ℝ)≤
      volume.real (a.nodeTriangle m).triangle.closedInterior*
        (∫ t, ‖Q (w t)‖^2 ∂volume.restrict (I.slab i)) := by
  intro Q w
  let C := a.nodeTriangle n
  let B := a.nodeTriangle m
  let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) ℝ
  let D := (M i).cellL2RestrictionInternal m hm
  let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
  let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
  let F := fun t => D (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i))))-
    (M i).cellCoordinateLaplacianLp_internal p m hm (PolynomialModule.eval t W)
  have comp_eq (v : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) : Q (D v)=R v := by
    apply Lp.ext
    exact (planeNVBSearchCellRestrictLp_ae_internal _ _).trans
      ((((M i).cellL2Restriction_ae_internal m hm v).filter_mono (ae_mono (Measure.restrict_mono_set volume h))).trans
        (planeNVBSearchCellRestrictLp_ae_internal _ _).symm)
  have hbound : ∀ᵐ t ∂volume.restrict (I.slab i),
      ‖R (f t)-C.searchValueProjectorInternal p.val (R (f t))‖^2≤‖Q (w t)‖^2 := by
    filter_upwards [planeNVBPrismVolumeResidual_ae_internal I M j p x hx f i m hm] with t ht
    have hres : w t=D (f t)-F t := by
      rw [ht]
      dsimp only [F]
      abel
    let S := (C.searchPolynomialMapInternal p.val).range
    let z : S := ⟨Q (F t),restrict_polynomial_range B C h p.val
      (planeNVBSearchCellFineForcing_mem_internal I M j p x hx f i m hm t)⟩
    have hb : BddBelow (Set.range fun v : S => ‖R (f t)-v.val‖) := ⟨0,by
      rintro _ ⟨v,rfl⟩
      exact norm_nonneg _⟩
    have hmin := (Submodule.starProjection_minimal (U:=S) (R (f t))).le.trans (ciInf_le hb z)
    rw [hres,map_sub,comp_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hmin 2
  let L := planeNVBSearchCellErrorOperatorInternal C (a.searchCellMeasure_le_domain_internal n) (C.searchValueProjectorInternal p.val)
  have htμ : volume.restrict (I.slab i)≤volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal]
    exact heatTimeSlabMeasure_le_global_internal _ _ _
  have h₁ := (L.comp_memLp' ((Lp.memLp f).mono_measure htμ)).integrable_norm_pow (p:=2) (by decide)
  have h₂ := (Q.comp_memLp' (Lp.memLp w)).integrable_norm_pow (p:=2) (by decide)
  have hsum := integral_mono_ae h₁ h₂ hbound
  rw [planeNVBSearchCellPrice_eq_data_of_noninternal_internal I M j p x hx f i n hinactive]
  exact mul_le_mul (measureReal_mono h B.triangle.isCompact_closedInterior.measure_lt_top.ne) hsum
    (integral_nonneg fun _ => sq_nonneg _) B.area_pos_internal.le

end SpaceTimeOptimality.Optimality

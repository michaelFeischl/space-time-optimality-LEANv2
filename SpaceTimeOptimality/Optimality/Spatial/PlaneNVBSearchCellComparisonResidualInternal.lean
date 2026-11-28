module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellPolynomialRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellWeakGradientInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineGradientInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForcingPolynomialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellIntegratedBestInternal

/-! Local two-solution best approximation on an arbitrary forest cell
contained in an actual competitor leaf. Both solutions use the same original
load and initial value; the gradient difference is retained explicitly. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Exact constant-one comparison of the physical fine price with the
restricted two-solution gradient difference and the original-load competitor
volume residual. Polynomial witnesses and integrability are derived. -/
theorem planeNVBSearchCellPrice_le_comparison_residual_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (F : TimePartition T) (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (Q : TimePartition T) (MQ : Fin Q.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hxF : x∈planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
    (hxQ : x∈planeNVBConformingFESpace p (MQ ⟨0,Q.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin Q.slabCount) (n m : PlaneNVBNode r) (hm : m∈(MQ i).val.leafNodes)
    (h : (a.nodeTriangle n).triangle.closedInterior ⊆ (a.nodeTriangle m).triangle.closedInterior) :
    let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
    let S := planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume h) ℝ
    let gF := planeNVBSearchCellFineGradientInternal F MF j p x hxF f
    let gQ := planeNVBSearchCellFineGradientInternal Q MQ j p x hxQ f
    let w := planeNVBPrismVolumeResidualInternal Q MQ j p x hxQ f i m hm
    (planeNVBSearchCellPriceInternal F MF j p x hxF f Q i n : ℝ) ≤
      (∫ t, ‖R (gF t-gQ t)‖^2 ∂volume.restrict (Q.slab i)) +
      volume.real (a.nodeTriangle m).triangle.closedInterior *
        (∫ t, ‖S (w t)‖^2 ∂volume.restrict (Q.slab i)) := by
  intro R S gF gQ w
  let C := a.nodeTriangle n
  let B := a.nodeTriangle m
  let V := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) ℝ
  let D := (MQ i).cellL2RestrictionInternal m hm
  let Rm := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal m) NVBPlane
  let Sg := planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume h) NVBPlane
  let P := (planeNVB_projectedTime_existsUnique_internal Q MQ j p x hxQ f).choose
  let W := planeNVBProjectedTimeFELiftInternal Q MQ j p x hxQ f i
  let H := fun t => D (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))) -
    (MQ i).cellCoordinateLaplacianLp_internal p m hm (PolynomialModule.eval t W)
  have comp_scalar (v : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) : S (D v)=V v := by
    apply Lp.ext
    exact (planeNVBSearchCellRestrictLp_ae_internal _ _).trans
      ((((MQ i).cellL2Restriction_ae_internal m hm v).filter_mono
        (ae_mono (Measure.restrict_mono_set volume h))).trans
        (planeNVBSearchCellRestrictLp_ae_internal _ _).symm)
  have comp_gradient (v : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane))) : Sg (Rm v)=R v := by
    apply Lp.ext
    exact (planeNVBSearchCellRestrictLp_ae_internal _ _).trans
      (((planeNVBSearchCellRestrictLp_ae_internal _ v).filter_mono
        (ae_mono (Measure.restrict_mono_set volume h))).trans
        (planeNVBSearchCellRestrictLp_ae_internal _ _).symm)
  have hfe (u : planeNVBConformingFESubmoduleInternal p (MQ i)) :
      R (SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val) ∈ (C.searchGradientMapInternal p.val).range := by
    let q := (MQ i).cellPolynomialLinear_internal p m hm u
    refine ⟨q,?_⟩
    calc
      C.searchGradientMapInternal p.val q = Sg (B.searchGradientMapInternal p.val q) :=
        (B.searchGradientMap_restrict_internal C h p.val q).symm
      _ = Sg (Rm (SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val)) :=
        congrArg Sg ((MQ i).searchCellGradient_eq_polynomial_internal p m hm u).symm
      _ = _ := comp_gradient _
  have hgradient : ∀ᵐ t ∂volume.restrict (Q.slab i),
      R (gQ t) ∈ (C.searchGradientMapInternal p.val).range := by
    have he := (planeNVBProjectedTimeFELift_spec_internal Q MQ j p x hxQ f i).2.1
    filter_upwards [planeNVBSearchCellFineGradient_ae_internal Q MQ j p x hxQ f i] with t ht
    rw [ht,← he t]
    exact hfe (PolynomialModule.eval t W)
  have hgrad_bound : ∀ᵐ t ∂volume.restrict (Q.slab i),
      ‖R (gF t)-C.searchGradientProjectorInternal p.val (R (gF t))‖^2 ≤ ‖R (gF t-gQ t)‖^2 := by
    filter_upwards [hgradient] with t ht
    let U := (C.searchGradientMapInternal p.val).range
    let z : U := ⟨R (gQ t),ht⟩
    have hb : BddBelow (Set.range fun v : U => ‖R (gF t)-v.val‖) := ⟨0,by
      rintro _ ⟨v,rfl⟩
      exact norm_nonneg _⟩
    have hmin := (Submodule.starProjection_minimal (U:=U) (R (gF t))).le.trans (ciInf_le hb z)
    exact (pow_le_pow_left₀ (norm_nonneg _) hmin 2).trans_eq
      (congrArg (fun v => ‖v‖^2) (R.map_sub (gF t) (gQ t))).symm
  have hvalue_bound : ∀ᵐ t ∂volume.restrict (Q.slab i),
      ‖V (f t)-C.searchValueProjectorInternal p.val (V (f t))‖^2 ≤ ‖S (w t)‖^2 := by
    filter_upwards [planeNVBPrismVolumeResidual_ae_internal Q MQ j p x hxQ f i m hm] with t ht
    have hres : w t=D (f t)-H t := by
      rw [ht]
      dsimp only [H]
      abel
    have hpoly : S (H t) ∈ (C.searchPolynomialMapInternal p.val).range := by
      obtain ⟨q,hq⟩ := planeNVBSearchCellFineForcing_mem_internal Q MQ j p x hxQ f i m hm t
      refine ⟨q,?_⟩
      calc
        C.searchPolynomialMapInternal p.val q = S (B.searchPolynomialMapInternal p.val q) :=
          (B.searchPolynomialMap_restrict_internal C h p.val q).symm
        _ = S (H t) := congrArg S hq
    let U := (C.searchPolynomialMapInternal p.val).range
    let z : U := ⟨S (H t),hpoly⟩
    have hb : BddBelow (Set.range fun v : U => ‖V (f t)-v.val‖) := ⟨0,by
      rintro _ ⟨v,rfl⟩
      exact norm_nonneg _⟩
    have hmin := (Submodule.starProjection_minimal (U:=U) (V (f t))).le.trans (ciInf_le hb z)
    rw [hres,map_sub,comp_scalar]
    exact pow_le_pow_left₀ (norm_nonneg _) hmin 2
  have htμ : volume.restrict (Q.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal]
    exact heatTimeSlabMeasure_le_global_internal _ _ _
  let LG := planeNVBSearchCellErrorOperatorInternal C (a.searchCellMeasure_le_domain_internal n)
    (C.searchGradientProjectorInternal p.val)
  let LV := planeNVBSearchCellErrorOperatorInternal C (a.searchCellMeasure_le_domain_internal n)
    (C.searchValueProjectorInternal p.val)
  have hg₁ := (LG.comp_memLp' ((Lp.memLp gF).mono_measure htμ)).integrable_norm_pow (p:=2) (by decide)
  have hg₂ := (R.comp_memLp' (((Lp.memLp gF).sub (Lp.memLp gQ)).mono_measure htμ)).integrable_norm_pow (p:=2) (by decide)
  have hv₁ := (LV.comp_memLp' ((Lp.memLp f).mono_measure htμ)).integrable_norm_pow (p:=2) (by decide)
  have hv₂ := (S.comp_memLp' (Lp.memLp w)).integrable_norm_pow (p:=2) (by decide)
  have hg := integral_mono_ae hg₁ hg₂ hgrad_bound
  have hv := integral_mono_ae hv₁ hv₂ hvalue_bound
  rw [planeNVBSearchCellPrice_eq_internal F MF j p x hxF f Q i n]
  exact add_le_add hg (mul_le_mul
    (measureReal_mono h B.triangle.isCompact_closedInterior.measure_lt_top.ne) hv
    (integral_nonneg fun _ => sq_nonneg _) B.area_pos_internal.le)

end SpaceTimeOptimality.Optimality

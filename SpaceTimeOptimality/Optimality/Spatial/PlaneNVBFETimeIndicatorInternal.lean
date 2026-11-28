module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeAmbientPolynomial
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeIndicatorCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalCompatibilityInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialTemporalEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalPerturbationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadRefinementInternal

/-! The physical temporal indicator on Y_I and its sharp change for two
slab trials evaluated with the same original load. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I₀ I : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ I)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (i : Fin I.slabCount)
    (B D : planeNVBSlabFETrialInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f)

private theorem uniqueTemporalValue {n : {d : ℕ // 0<d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (j : ℕ) (i : Fin I.slabCount) (U : PolynomialModule ℝ (SpatialH10 n Ω))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T I f) :
    ∃! η : NNReal, IsHeatPhysicalTemporalIndicatorSqInternal n Ω I j i U f η := by
  let := spatialH10DualRieszInnerInternal n Ω
  let : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  have hlen := I.cut_strictMono i.castSucc_lt_succ
  obtain ⟨g,hg,unique⟩ := hf.existsUnique_derivative_on_subinterval n Ω T I f i le_rfl hlen le_rfl
  let d := heatSlabDataOscillationInternal j (I.cut i.castSucc) (I.cut i.succ) hlen g
  let v := ‖heatPhysicalGradientDefectInternal n Ω I j i U‖^2
  refine ⟨⟨v+d,add_nonneg (sq_nonneg _) (heatSlabDataOscillationInternal_nonneg ..)⟩,
    ⟨g,hg,rfl⟩,?_⟩
  rintro η ⟨g',hg',he⟩
  obtain rfl : g'=g := unique g' hg'
  exact Subtype.ext he

include hI hf in
/-- The unique squared temporal indicator of an arbitrary member of Y_I
uses the actual derivative of the given load on the current physical slab. -/
theorem planeNVBFETimeIndicatorSq_existsUnique_internal :
    ∃! η : NNReal, IsHeatPhysicalTemporalIndicatorSqInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω I j i
      (planeNVBFETimeAmbientPolynomialInternal I j M p i B) f η := by
  exact uniqueTemporalValue I j i (planeNVBFETimeAmbientPolynomialInternal I j M p i B) f
    (hf.of_refinement_internal hI)

theorem planeNVBFETimeIndicatorSq_spec_internal :
    IsHeatPhysicalTemporalIndicatorSqInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω I j i
      (planeNVBFETimeAmbientPolynomialInternal I j M p i B) f
      (planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i B f hf) := by
  exact (isHeatPhysicalSourceTemporalIndicatorSq_iff_algebraic_internal
    ⟨2,Nat.zero_lt_succ 1⟩ Ω I j i
    ⟨planeNVBFETimeAmbientPolynomialInternal I j M p i B, by
      intro m hm
      change (planeNVBConformingFESubmoduleInternal p (M i)).subtype (B.val.coeff m) = 0
      rw [B.property.1 m hm,map_zero]⟩ f _).mp
      ((planeNVBFETimeIndicatorSq_characterization I₀ I j hI M p i B f hf _).mpr rfl)

/-- The change of temporal indicators costs at most the explicit degree-only
factor times the physical L² slab norm of the difference of the spatial gradients. -/
theorem planeNVBFETimeIndicator_perturbation_internal :
    |Real.sqrt (planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i B f hf).val -
      Real.sqrt (planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i D f hf).val| ≤
      Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)) *
        ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono i.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω)
            (planeNVBFETimeAmbientPolynomialInternal I j M p i B -
              planeNVBFETimeAmbientPolynomialInternal I j M p i D))‖ := by
  have degree (W : planeNVBSlabFETrialInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i)
      (m : ℕ) (hm : j+2<m) :
      (planeNVBFETimeAmbientPolynomialInternal I j M p i W).coeff m=0 := by
    change (planeNVBConformingFESubmoduleInternal p (M i)).subtype (W.val.coeff m)=0
    rw [W.property.1 m hm,map_zero]
  exact heatPhysicalTemporal_indicators_perturbation_internal ⟨2,Nat.zero_lt_succ 1⟩ Ω I j i
    (planeNVBFETimeAmbientPolynomialInternal I j M p i B) (planeNVBFETimeAmbientPolynomialInternal I j M p i D)
    (degree B) (degree D) f _ _
    (planeNVBFETimeIndicatorSq_spec_internal I₀ I j hI M p i B f hf)
    (planeNVBFETimeIndicatorSq_spec_internal I₀ I j hI M p i D f hf)

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- The L² class in the perturbation bound evaluates almost everywhere
as the actual difference of the two finite-element spatial gradients. -/
theorem planeNVBFETime_gradientChange_ae_internal :
    let U := planeNVBFETimeAmbientPolynomialInternal I j M p i B
    let V := planeNVBFETimeAmbientPolynomialInternal I j M p i D
    let G := PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) (U-V)
    ∀ᵐ t ∂volume.restrict (I.slab i),
      heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono i.castSucc_lt_succ) G t =
        SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t B.val).val -
        SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t D.val).val := by
  intro U V G
  let S := planeNVBConformingFESubmoduleInternal p (M i)
  let grad := spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal G _ _
    (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp] with t he
  have hu : PolynomialModule.eval t U = S.subtype (PolynomialModule.eval t B.val) :=
    PolynomialModule.eval_map ℝ S.subtype B.val t
  have hv : PolynomialModule.eval t V = S.subtype (PolynomialModule.eval t D.val) :=
    PolynomialModule.eval_map ℝ S.subtype D.val t
  have heval : PolynomialModule.eval t G = grad (PolynomialModule.eval t (U-V)) :=
    PolynomialModule.eval_map ℝ grad (U-V) t
  refine he.trans (heval.trans ?_)
  rw [map_sub,hu,hv,map_sub]
  exact congrArg₂ (fun v w : SpatialVectorL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω => v-w)
    (spatialH10GradientLinear_apply ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t B.val).val)
    (spatialH10GradientLinear_apply ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t D.val).val)

/-- At the selected FE polynomial this is the temporal component of the
established simultaneous solution and physical indicator. -/
theorem planeNVBFETimeIndicatorSq_selected_internal
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩)) :
    planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i
      ⟨planeNVBProjectedTimeFELiftInternal I M j p x hx f i,
        planeNVBProjectedTimeFELift_mem_slabTrial_internal I M p i j x hx f⟩ f hf =
      (planeNVB_solvedTemporalIndicators_existsUnique_internal I₀ I j hI M p x hx f hf).choose.2 i := by
  let z := planeNVB_solvedTemporalIndicators_existsUnique_internal I₀ I j hI M p x hx f hf
  let u := planeNVB_projectedTime_existsUnique_internal I M j p x hx f
  let W : planeNVBSlabFETrialInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i :=
    ⟨planeNVBProjectedTimeFELiftInternal I M j p x hx f i,
      planeNVBProjectedTimeFELift_mem_slabTrial_internal I M p i j x hx f⟩
  have proj : planeNVBFETimeAmbientPolynomialInternal I j M p i W = u.choose i := by
    apply PolynomialModule.coeff_injective
    ext m
    rfl
  have eq : z.choose.1=u.choose := u.choose_spec.2 _ z.choose_spec.1.1
  have hη := z.choose_spec.1.2 i
  rw [eq,←proj] at hη
  exact (planeNVBFETimeIndicatorSq_existsUnique_internal I₀ I j hI M p i W f hf).unique
    (planeNVBFETimeIndicatorSq_spec_internal I₀ I j hI M p i W f hf) hη

end SpaceTimeOptimality.Optimality

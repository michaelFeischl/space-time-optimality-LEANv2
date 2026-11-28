module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphResidualBoundInternal

/-! The indefinite integral of an arbitrary L²(V) test is a genuine
zero-initial graph member with the pivot of this test as its derivative. -/

public section

open TopologicalSpace MeasureTheory Set Filter
open scoped Interval

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {t : ℝ // 0<t})

local notation "V" => SpatialH10 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)

/-- Every Bochner L²(V) test y has an actual zero-initial-trace trial
whose V-valued field is its time primitive and whose V* derivative is Jy. -/
theorem heatWeakGraph_volterra_trial_internal (y : Lp V 2 μT) :
    ∃ g : HeatWeakTimeGraphInternal n Ω T,
      heatWeakTimeGraphTraceZeroLinearInternal n Ω T g=0 ∧
      heatWeakTimeGraphDerivativeInternal n Ω T g=heatTimePivotLpInternal n Ω T y ∧
      (show Lp V 2 μT from g.val) =ᵐ[μT] fun t => ∫ s in (0:ℝ)..t, (y s : V) := by
  let : CompleteSpace D := by unfold SpatialH10Dual; infer_instance
  let d : Lp D 2 μT := heatTimePivotLpInternal n Ω T y
  let F (t : ℝ) := ∫ s in (0:ℝ)..t, (y s : V)
  let H (t : ℝ) := ∫ s in (0:ℝ)..t, (d s : D)
  let K := spatialH10ValueContinuousInternal n Ω
  let J := (spatialGelfandPivotCLMInternal n Ω).comp K
  have hY : IntegrableOn (y : ℝ → V) (Ioo 0 T.val) := (Lp.memLp y).integrable (by norm_num)
  have hy := (intervalIntegrable_iff_integrableOn_Ioo_of_le T.property.le).mpr hY
  have hd := (intervalIntegrable_iff_integrableOn_Ioo_of_le T.property.le).mpr ((Lp.memLp d).integrable (by norm_num))
  have hF : ContinuousOn F (Icc 0 T.val) := by
    simpa only [F,uIcc_of_le T.property.le] using intervalIntegral.continuousOn_primitive_interval' hy left_mem_uIcc
  have hH : ContinuousOn H (Icc 0 T.val) := by
    simpa only [H,uIcc_of_le T.property.le] using intervalIntegral.continuousOn_primitive_interval' hd left_mem_uIcc
  have hm : MemLp F 2 μT := (memLp_two_iff_integrable_sq_norm
    ((hF.integrableOn_Icc.mono_set Ioo_subset_Icc_self).aestronglyMeasurable)).mpr
      ((hF.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  let f := hm.toLp F
  have hJ (t : ℝ) (ht : t∈Icc 0 T.val) : H t=J (F t) := by
    have hsub := Ioo_subset_Ioo (le_refl (0:ℝ)) ht.2
    dsimp only [H,F]
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,← J.integral_comp_comm (hY.mono_set hsub)]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) (heatTimePivotLpInternal_coeFn_ae_internal n Ω T y))
  have hcompat : HasHeatWeakTimeDerivativeInternal n Ω T f d := by
    apply heatWeakTimeFTCReverseInternal n Ω T f d
    refine ⟨H,hH,?_,?_⟩
    · filter_upwards [hm.coeFn_toLp,heatTimePivotLpInternal_coeFn_ae_internal n Ω T f,
        ae_restrict_mem measurableSet_Ioo] with t hv hp ht
      exact (hJ t ⟨ht.1.le,ht.2.le⟩).trans ((congrArg J hv.symm).trans hp.symm)
    · intro s hs t ht
      have cut (z : ℝ) (hz : z∈Icc 0 T.val) : IntervalIntegrable (d : ℝ → D) volume 0 z :=
        hd.mono_set (by simpa only [uIcc_of_le hz.1,uIcc_of_le T.property.le] using Icc_subset_Icc le_rfl hz.2)
      exact intervalIntegral.integral_interval_sub_left (cut t ht) (cut s hs)
  let g : HeatWeakTimeGraphInternal n Ω T := ⟨f,⟨d,hcompat⟩⟩
  let C : C(Icc (0:ℝ) T.val,SpatialL2 n Ω) := ⟨fun t => K (F t.val), K.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hF)⟩
  have hC : C=(heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T g).choose := by
    apply (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T g).choose_spec.2
    filter_upwards [hm.coeFn_toLp,heatWeakTimeGraphValueHInternal_ae n Ω T g] with t hf ht hmem
    exact (congrArg K hf.symm).trans ht.symm
  refine ⟨g,?_,((heatWeakTimeGraphInternal_hasDerivative_iff n Ω T g d).mp hcompat).symm,hm.coeFn_toLp⟩
  change (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T g).choose ⟨0,le_rfl,T.property.le⟩=0
  rw [← hC]
  change K (∫ s in (0:ℝ)..0, (y s : V))=0
  rw [intervalIntegral.integral_same,map_zero]

end SpaceTimeOptimality.Optimality

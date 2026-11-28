module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPolynomialEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAmbientXInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphCoordinatesInternal

/-! The norm of a same-trace graph difference whose continuous values
are physical slab polynomials, without a derivative matching premise. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- A continuous, piecewise-polynomial value difference with equal
initial traces has its full ambient graph norm computed by integrating
the strong value and pivot derivative of every physical polynomial. -/
theorem oneDimDirichlet_ambientDistance_eq_internal (I : TimePartition T)
    (x y : HeatAmbientXFTCIntersection n₁ D.openDomain T)
    (v : C(Icc (0:ℝ) T.val,V)) (P : Fin I.slabCount → PolynomialModule ℝ V)
    (hv : ∀ᵐ t ∂μT,∀ ht : t∈Icc 0 T.val,v ⟨t,ht⟩=
      (show Lp V 2 μT from x.val.1-y.val.1) t)
    (hzero : v ⟨0,le_rfl,T.property.le⟩=0)
    (hP : ∀ i t, t∈Icc (I.cut i.castSucc) (I.cut i.succ) →
      ∀ ht : t∈Icc 0 T.val,v ⟨t,ht⟩=PolynomialModule.eval t (P i)) :
    let J := (spatialGelfandPivotCLMInternal n₁ D.openDomain).comp (spatialH10ValueContinuousInternal n₁ D.openDomain)
    ‖heatAmbientGraphPointInternal n₁ D.openDomain T x-heatAmbientGraphPointInternal n₁ D.openDomain T y‖^2 =
      ∑ i,oneDimDirichletPolynomialEnergyInternal (I.cut i.castSucc) (I.cut i.succ) J (P i) := by
  letI : CompleteSpace (SpatialH10Dual n₁ D.openDomain) := by unfold SpatialH10Dual; infer_instance
  letI : InnerProductSpace ℝ (SpatialH10Dual n₁ D.openDomain) := spatialH10DualRieszInnerInternal _ _
  intro J
  let e : Lp V 2 μT := x.val.1-y.val.1
  let V₀ := spatialH10ValueContinuousInternal n₁ D.openDomain
  let g (t : ℝ) := v (projIcc 0 T.val T.property.le t)
  have hg : Continuous g := v.continuous.comp continuous_projIcc
  have hgP (i) (t) (ht : t∈Icc (I.cut i.castSucc) (I.cut i.succ)) : g t=PolynomialModule.eval t (P i) := by
    have hT : t∈Icc 0 T.val := by
      constructor
      · rw [← I.cut_zero]
        exact (I.cut_strictMono.monotone (Fin.zero_le i.castSucc)).trans ht.1
      · rw [← I.cut_last]
        exact ht.2.trans (I.cut_strictMono.monotone (Fin.le_last i.succ))
    simpa only [g,projIcc_of_mem _ hT] using hP i t ht hT
  obtain ⟨d,hd,hFTC⟩ := I.mapped_piecewisePolynomial_FTC_internal J P g hgP
  have hge : g=ᵐ[μT] e := by
    filter_upwards [hv,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=T.val))] with t he ht
    have hc : t∈Icc 0 T.val := ⟨ht.1.le,ht.2.le⟩
    simpa only [g,projIcc_of_mem _ hc] using he hc
  let eJ := heatTimePivotLpInternal n₁ D.openDomain T e
  have hJ : (fun t => J (g t)) =ᵐ[μT] (show Lp (SpatialH10Dual n₁ D.openDomain) 2 μT from eJ) := by
    filter_upwards [hge,heatTimePivotLpInternal_coeFn_ae_internal n₁ D.openDomain T e] with t he h
    exact (congrArg J he).trans h.symm
  let pair : HeatBochnerH1VDualFTCPairs n₁ D.openDomain T :=
    ⟨(eJ,d),⟨fun t => J (g t),(J.continuous.comp hg).continuousOn,hJ,hFTC⟩⟩
  let z : HeatAmbientXFTCIntersection n₁ D.openDomain T := ⟨(e,pair),rfl⟩
  let w := heatAmbientAsWeakGraphInternal n₁ D.openDomain T z
  let H : C(Icc (0:ℝ) T.val,SpatialL2 n₁ D.openDomain) := ⟨fun t => V₀ (v t),V₀.continuous.comp v.continuous⟩
  have hw : H=(heatWeakTimeGraph_HTrace_existsUnique_internal n₁ D.openDomain T w).choose := by
    apply (heatWeakTimeGraph_HTrace_existsUnique_internal n₁ D.openDomain T w).choose_spec.2
    filter_upwards [hv,heatWeakTimeGraphValueHInternal_ae n₁ D.openDomain T w] with t he h
    intro ht
    exact (congrArg V₀ (he ⟨ht.1.le,ht.2.le⟩)).trans h.symm
  have ht0 : H ⟨0,le_rfl,T.property.le⟩=0 := by change V₀ (v _)=_; rw [hzero,map_zero]
  have hval (i : Fin I.slabCount) : ⇑e=ᵐ[volume.restrict (I.slab i)] fun t => PolynomialModule.eval t (P i) := by
    have hμ : volume.restrict (I.slab i)≤μT := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
      exact heatTimeSlabMeasure_le_global_internal T I i
    filter_upwards [hge.filter_mono (ae_mono hμ),ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=I.cut i.castSucc) (b:=I.cut i.succ))] with t he ht
    exact he.symm.trans (hgP i t ⟨ht.1.le,ht.2⟩)
  rw [heatAmbientGraphPoint_dist_sq_internal n₁ D.openDomain T x y z rfl,
    heatAmbientXSourceEnergyInternal_eq_gradient_integral,← heatTimeL2V_gradient_norm_sq_integral_internal]
  change ‖d‖^2+‖e‖^2+‖(heatWeakTimeGraph_HTrace_existsUnique_internal n₁ D.openDomain T w).choose ⟨0,le_rfl,T.property.le⟩‖^2=_
  rw [← hw,ht0,norm_zero,zero_pow (by decide : 2≠0),add_zero,← I.sum_slab_energy_of_ae_internal e _ hval,
    ← I.sum_slab_energy_of_ae_internal d _ hd,add_comm,← Finset.sum_add_distrib]
  rfl

end SpaceTimeOptimality.Optimality

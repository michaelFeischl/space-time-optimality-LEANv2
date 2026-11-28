module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialFTCInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXSourceEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXSourceCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatDualRieszInnerInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTimePolynomialInverseInternal
public import Mathlib.Topology.Order.ProjIcc

/-! The actual one-dimensional Radau trial realizes the ambient parabolic FTC
graph with the same global value class and its physical slab derivatives. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (roots : {n : ℕ // 0<n}) (T : {t : ℝ // 0<t})
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  (u : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k)

private theorem ambient_exists :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {j : ℕ // 0<j} := ⟨1,Nat.zero_lt_one⟩
    let V := spatialH10ValueContinuousInternal n domain.openDomain
    let F := (spatialGelfandPivotCLMInternal n domain.openDomain).comp V
    let P := fun i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
    ∃ x : HeatAmbientXFTCIntersection n domain.openDomain T, x.val.1 = u.val.val ∧
      ∀ i, ∀ᵐ t ∂volume.restrict (Q.time.slab i), (show Lp (SpatialH10Dual n domain.openDomain) 2
        (volume.restrict (Ioo 0 T.val)) from x.val.2.val.2) t = F (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i))) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro n V F P
  let v := oneDimRadauTrialContinuousRepresentative domain roots T Q p k u
  let U := fun t => v (projIcc 0 T.val T.property.le t)
  have hlocal (i : Fin Q.time.slabCount) (t : ℝ) (ht : t∈Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ)) :
      U t=PolynomialModule.eval t (P i) := by
    have hg : t∈Icc 0 T.val := by
      constructor
      · rw [← Q.time.cut_zero]
        exact (Q.time.cut_strictMono.monotone (Fin.zero_le i.castSucc)).trans ht.1
      · rw [← Q.time.cut_last]
        exact ht.2.trans (Q.time.cut_strictMono.monotone (Fin.le_last i.succ))
    rw [show U t=v ⟨t,hg⟩ by simp only [U,projIcc_of_mem _ hg]]
    exact ((oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose_spec.1).2.2 t ht hg
  obtain ⟨d,hd,hFTC⟩ := Q.time.mapped_piecewisePolynomial_FTC_internal F P U hlocal
  let xV := heatTimePivotLpInternal n domain.openDomain T u.val.val
  have hv := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k u v).mp rfl
  have hcont : Continuous U := v.continuous.comp continuous_projIcc
  have hsame : (fun t => F (U t)) =ᵐ[volume.restrict (Ioo 0 T.val)] (show Lp (SpatialH10Dual n domain.openDomain) 2
      (volume.restrict (Ioo 0 T.val)) from xV) := by
    filter_upwards [hv,heatTimePivotLpInternal_coeFn_ae_internal n domain.openDomain T u.val.val,ae_restrict_mem measurableSet_Ioo] with t ht hp htmem
    have hc : t∈Icc 0 T.val := ⟨htmem.1.le,htmem.2.le⟩
    rw [show U t=(u.val.val : ℝ → SpatialH10 n domain.openDomain) t by simpa only [U,projIcc_of_mem _ hc] using ht hc]
    exact hp.symm
  let Y : HeatBochnerH1VDualFTCPairs n domain.openDomain T :=
    ⟨(xV,d),⟨fun t => F (U t),(F.continuous.comp hcont).continuousOn,hsame,hFTC⟩⟩
  exact ⟨⟨(u.val.val,Y),rfl⟩,rfl,hd⟩

/-- The same Radau trial as an actual global H¹(V*) ∩ L²(V) graph element. -/
noncomputable def oneDimRadauTrialAmbientX_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    HeatAmbientXFTCIntersection ⟨1,Nat.zero_lt_one⟩ domain.openDomain T :=
  (ambient_exists domain roots T Q p k u).choose

theorem oneDimRadauTrialAmbientX_value_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    (oneDimRadauTrialAmbientX_internal domain roots T Q p k u).val.1 = u.val.val :=
  (ambient_exists domain roots T Q p k u).choose_spec.1

/-- The weak dual derivative coincides on every half-open slab with the
physical derivative of the unique local trial polynomial under the Gelfand pivot. -/
theorem oneDimRadauTrialAmbientX_derivative_ae_internal (i : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {j : ℕ // 0<j} := ⟨1,Nat.zero_lt_one⟩
    let F := (spatialGelfandPivotCLMInternal n domain.openDomain).comp (spatialH10ValueContinuousInternal n domain.openDomain)
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
    let x := oneDimRadauTrialAmbientX_internal domain roots T Q p k u
    ∀ᵐ t ∂volume.restrict (Q.time.slab i), (show Lp (SpatialH10Dual n domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)) from x.val.2.val.2) t =
      F (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)) :=
  (ambient_exists domain roots T Q p k u).choose_spec.2 i

/-- The printed three-term ambient energy of an actual trial equals the sums
of its physical derivative and value energies plus its actual initial H trace. -/
theorem oneDimRadauTrialAmbientX_energy_eq_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {j : ℕ // 0<j} := ⟨1,Nat.zero_lt_one⟩
    let V := spatialH10ValueContinuousInternal n domain.openDomain
    let F := (spatialGelfandPivotCLMInternal n domain.openDomain).comp V
    let P := fun i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
    let v := oneDimRadauTrialContinuousRepresentative domain roots T Q p k u
    let x := oneDimRadauTrialAmbientX_internal domain roots T Q p k u
    heatAmbientXSourceEnergyInternal n domain.openDomain T x =
      (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, ‖F (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))‖^2) +
      (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, ‖PolynomialModule.eval t (P i)‖^2) +
      ‖V (v ⟨0,le_rfl,T.property.le⟩)‖^2 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  intro n V F P v x
  let U : Lp (SpatialH10 n domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)) := u.val.val
  let d : Lp (SpatialH10Dual n domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)) := x.val.2.val.2
  have hx : x.val.1=u.val.val := oneDimRadauTrialAmbientX_value_internal domain roots T Q p k u
  have hv := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k u v).mp rfl
  have hU (i : Fin Q.time.slabCount) : ⇑U =ᵐ[volume.restrict (Q.time.slab i)] fun t => PolynomialModule.eval t (P i) := by
    have hle : volume.restrict (Q.time.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i]
      exact heatTimeSlabMeasure_le_global_internal T Q.time i
    filter_upwards [hv.filter_mono (ae_mono hle),ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := Q.time.cut i.castSucc) (b := Q.time.cut i.succ))] with t ht htime
    have hglobal := oneDimSlab_mem_global_internal Q i ⟨t,htime⟩
    exact (ht hglobal).symm.trans (((oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose_spec.1).2.2 t ⟨htime.1.le,htime.2⟩ hglobal)
  have hval := Q.time.sum_slab_energy_of_ae_internal U _ hU
  have hder := Q.time.sum_slab_energy_of_ae_internal d _ (oneDimRadauTrialAmbientX_derivative_ae_internal domain roots T Q p k u)
  let w : HeatWeakTimeGraphInternal n domain.openDomain T :=
    ⟨x.val.1,⟨x.val.2.val.2,heatFTC_pivot_weak_internal n domain.openDomain T x.val.1 x.val.2 x.property⟩⟩
  let G := (heatWeakTimeGraph_HTrace_existsUnique_internal n domain.openDomain T w).choose
  let H : C(Icc (0:ℝ) T.val, SpatialL2 n domain.openDomain) := ⟨fun t => V (v t), V.continuous.comp v.continuous⟩
  have hG : H=G := by
    apply (heatWeakTimeGraph_HTrace_existsUnique_internal n domain.openDomain T w).choose_spec.2
    filter_upwards [hv,heatWeakTimeGraphValueHInternal_ae n domain.openDomain T w] with t ht hH
    intro hm
    change V (v ⟨t,_⟩)=(heatWeakTimeGraphValueHInternal n domain.openDomain T w) t
    rw [ht,hH]
    exact congrArg (fun z : HeatTimeL2V n domain.openDomain T => V ((show Lp (SpatialH10 n domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)) from z) t)) hx.symm
  have henergy := heatAmbientXSourceEnergyInternal_eq_gradient_integral n domain.openDomain T x
  rw [← heatTimeL2V_gradient_norm_sq_integral_internal] at henergy
  change heatAmbientXSourceEnergyInternal n domain.openDomain T x=‖d‖^2+
    ‖(show Lp (SpatialH10 n domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)) from x.val.1)‖^2+‖G ⟨0,le_rfl,T.property.le⟩‖^2 at henergy
  rw [henergy,← hG,hx,hval,hder]
  rfl

/-- Summing the physical weighted time-derivative terms over the actual
trial mesh bounds them by the ambient graph energy, uniformly in every
slab length. The same theorem applies to a fine trial representing a difference. -/
theorem oneDimRadauTrial_weightedHDerivative_le_ambientX_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {j : ℕ // 0<j} := ⟨1,Nat.zero_lt_one⟩
    let V := spatialH10ValueContinuousInternal n domain.openDomain
    let P := fun i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
    let x := oneDimRadauTrialAmbientX_internal domain roots T Q p k u
    (∑ i, Q.time.slabLength i * ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
      ‖V (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))‖^2) ≤
      (max 1 (heatTemporalInverseSquaredConstantInternal k.val))/2 * heatAmbientXSourceEnergyInternal n domain.openDomain T x := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro n V P x
  let F := (spatialGelfandPivotCLMInternal n domain.openDomain).comp V
  let C := heatTemporalInverseSquaredConstantInternal k.val
  let A (i : Fin Q.time.slabCount) := ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
    ‖F (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))‖^2
  let B (i : Fin Q.time.slabCount) := ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, ‖PolynomialModule.eval t (P i)‖^2
  have hloc (i : Fin Q.time.slabCount) := heatSpatialH10Polynomial_derivative_graph_energy_internal n domain.openDomain
    _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) k.val (P i)
    ((oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose_spec.1).1
  apply (Finset.sum_le_sum (fun i _ => hloc i)).trans
  change (∑ i, (A i+C*B i)/2) ≤ _
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,oneDimRadauTrialAmbientX_energy_eq_internal domain roots T Q p k u]
  let D := max 1 C
  have hA : 0≤∑ i,A i := Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg (Q.time.cut_strictMono i.castSucc_lt_succ).le (fun _ _ => sq_nonneg _)
  have hB : 0≤∑ i,B i := Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg (Q.time.cut_strictMono i.castSucc_lt_succ).le (fun _ _ => sq_nonneg _)
  have h₁ : (∑ i,A i) ≤ D*(∑ i,A i) := le_mul_of_one_le_left hA (le_max_left _ _)
  have h₂ : C*(∑ i,B i) ≤ D*(∑ i,B i) := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  let v := oneDimRadauTrialContinuousRepresentative domain roots T Q p k u
  have ht := mul_nonneg (show 0≤D from zero_le_one.trans (le_max_left _ _)) (sq_nonneg ‖V (v ⟨0,le_rfl,T.property.le⟩)‖)
  change ((∑ i,A i) + C*(∑ i,B i))/2 ≤ D/2*((∑ i,A i)+(∑ i,B i)+‖V (v ⟨0,le_rfl,T.property.le⟩)‖^2)
  linarith only [h₁,h₂,ht]

end SpaceTimeOptimality.Optimality

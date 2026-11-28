module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10IntervalCoordinatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A physical primitive for the scalar-coordinate weak gradient of every
zero-boundary Sobolev function on an interval. -/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0<n})

variable (D : SpatialInterval)
local notation "μD" => volume.restrict (Ioo D.left D.right)
local notation "H" => Lp ℝ 2 μD

/-- The physical value as a scalar L² class in the interval coordinate. -/
@[expose] noncomputable def SpatialInterval.h10CoordinateValueInternal [Fact (Bornology.IsBounded (D.openDomain : Set X₁))] :
    SpatialH10 n₁ D.openDomain →L[ℝ] H :=
  D.coordinatePullbackInternal.toContinuousLinearMap.comp (spatialH10ValueContinuousInternal n₁ D.openDomain)

/-- The physical weak derivative in the same scalar interval coordinate. -/
@[expose] noncomputable def SpatialInterval.h10CoordinateDerivativeInternal [Fact (Bornology.IsBounded (D.openDomain : Set X₁))] :
    SpatialH10 n₁ D.openDomain →L[ℝ] H :=
  let c := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 1 => ℝ) 0
  D.coordinatePullbackInternal.toContinuousLinearMap.comp ((c.compLpL 2 _).comp (oneDimGradientCLM_internal D))

private theorem primitiveAt_continuous (t : ℝ) (ht : t∈Icc D.left D.right) :
    Continuous (fun g : H => ∫ s in D.left..t, (g s : ℝ)) := by
  let w : H := indicatorConstLp 2 measurableSet_Ioo (measure_ne_top μD (Ioo D.left t)) (1:ℝ)
  have he (g : H) : ⟪w,g⟫_ℝ = ∫ s in D.left..t, (g s : ℝ) := by
    rw [intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
    change ⟪indicatorConstLp 2 measurableSet_Ioo _ (1:ℝ),g⟫_ℝ=_
    rw [L2.inner_indicatorConstLp_one,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl ht.2)]
  exact (continuous_const.inner continuous_id).congr he

/-- Limits of primitives of test functions keep their two zero traces and
their actual L² derivative, with no mesh regularity involved. -/
private theorem primitive_closed :
    IsClosed {z : H × H | (z.1 =ᵐ[μD] fun t => ∫ s in D.left..t, (z.2 s : ℝ)) ∧
      (∫ s in D.left..D.right, (z.2 s : ℝ))=0} := by
  apply IsSeqClosed.isClosed
  intro z x hz hlim
  have hv := continuous_fst.continuousAt.tendsto.comp hlim
  have hg := continuous_snd.continuousAt.tendsto.comp hlim
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  constructor
  · filter_upwards [hae,ae_all_iff.mpr (fun j : ℕ => (hz (ns j)).1),ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht hval hmem
    have hp := (primitiveAt_continuous D t ⟨hmem.1.le,hmem.2.le⟩).continuousAt.tendsto.comp (hg.comp hns.tendsto_atTop)
    apply tendsto_nhds_unique ht
    exact hp.congr (fun j => (hval j).symm)
  · have hp := (primitiveAt_continuous D D.right ⟨D.left_lt_right.le,le_rfl⟩).continuousAt.tendsto.comp hg
    exact tendsto_nhds_unique hp (tendsto_const_nhds.congr (fun j => (hz j).2.symm))

private theorem smooth_primitive [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (u : SpatialH10 n₁ D.openDomain) (φ : SpatialTestFunction n₁ D.openDomain)
    (hφ : (u.value.val, u.gradient n₁ D.openDomain)=spatialSmoothGraph n₁ D.openDomain φ) :
    (D.h10CoordinateValueInternal u =ᵐ[μD] fun t => ∫ s in D.left..t, (D.h10CoordinateDerivativeInternal u s : ℝ)) ∧
    (∫ s in D.left..D.right, (D.h10CoordinateDerivativeInternal u s : ℝ))=0 := by
  let ψ : TestFunction D.openDomain ℝ ⊤ := φ
  let X : ℝ → X₁ := fun t => EuclideanSpace.single 0 t
  let g (t : ℝ) := gradient (ψ : X₁ → ℝ) (X t) 0
  have hψ : Continuous (fun t => gradient (ψ : X₁ → ℝ) t) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ X₁).symm.continuous.comp (ψ.contDiff.continuous_fderiv (by simp))
  have hX : ∀ t, HasDerivAt X (EuclideanSpace.single 0 (1:ℝ)) t := by
    intro t
    have he : X=fun s : ℝ => s • (EuclideanSpace.single 0 (1:ℝ) : X₁) := by
      funext s; ext j; fin_cases j; simp [X,EuclideanSpace.single]
    rw [he]
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1:ℝ) : X₁)
  have hXcont := continuous_iff_continuousAt.mpr (fun t => (hX t).continuousAt)
  have hg : Continuous g := (PiLp.continuous_apply (p:=2) (β:=fun _ : Fin 1 => ℝ) 0).comp (hψ.comp hXcont)
  have hder (t : ℝ) : HasDerivAt (fun s => ψ (X s)) (g t) t := by
    have hd := (ψ.contDiff.differentiable (by simp) (x:=X t)).hasFDerivAt.comp_hasDerivAt t (hX t)
    simpa [Function.comp_def,← inner_gradient_left,EuclideanSpace.inner_single_right,g] using hd
  have houtcome {z : ℝ} (hz : z≤D.left ∨ D.right≤z) : ψ (X z)=0 := by
    by_contra hn
    have hmem := ψ.tsupport_subset (subset_tsupport ψ hn)
    change D.left < X z 0 ∧ X z 0 < D.right at hmem
    change D.left<z ∧ z<D.right at hmem
    rcases hz with h|h <;> linarith
  have hval := congrArg Prod.fst hφ
  have hgrad := congrArg Prod.snd hφ
  have hval' : (show Lp ℝ 2 (volume.restrict (D.openDomain : Set X₁)) from u.value.val) =ᵐ[volume.restrict (D.openDomain : Set X₁)] ψ := by
    rw [show u.value.val=(spatialSmoothGraph n₁ D.openDomain φ).1 from hval]
    exact (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
      (μ:=volume.restrict (D.openDomain : Set X₁)) (p:=2)).coeFn_toLp
  have hgrad' : (show Lp X₁ 2 (volume.restrict (D.openDomain : Set X₁)) from u.gradient n₁ D.openDomain) =ᵐ[volume.restrict (D.openDomain : Set X₁)] gradient (ψ : X₁ → ℝ) := by
    rw [show u.gradient n₁ D.openDomain=(spatialSmoothGraph n₁ D.openDomain φ).2 from hgrad]
    have hcompact : HasCompactSupport (fun x => gradient (ψ : X₁ → ℝ) x) := by
      unfold gradient
      exact (ψ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
    exact (hψ.memLp_of_hasCompactSupport hcompact (μ:=volume.restrict (D.openDomain : Set X₁)) (p:=2)).coeFn_toLp
  have hv : D.h10CoordinateValueInternal u =ᵐ[μD] fun t => ψ (X t) := by
    change D.coordinatePullbackInternal (spatialH10ValueContinuousInternal n₁ D.openDomain u) =ᵐ[_] _
    rw [spatialH10ValueContinuousInternal_apply]
    exact (D.coordinatePullback_ae_internal _).trans (D.coordinate_measurePreserving_internal.quasiMeasurePreserving.ae hval')
  have hg' : D.h10CoordinateDerivativeInternal u =ᵐ[μD] g := by
    let c := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 1 => ℝ) 0
    change D.coordinatePullbackInternal (c.compLpL 2 _ (oneDimGradientCLM_internal D u)) =ᵐ[_] _
    rw [oneDimGradientCLM_internal_apply]
    apply (D.coordinatePullback_ae_internal _).trans
    apply D.coordinate_measurePreserving_internal.quasiMeasurePreserving.ae (p:=fun x =>
      c.compLpL 2 _ (u.gradient n₁ D.openDomain) x=gradient (ψ : X₁ → ℝ) x 0)
    filter_upwards [c.coeFn_compLp (u.gradient n₁ D.openDomain),hgrad'] with x h1 h2
    exact h1.trans (congrArg c h2)
  have hFTC (t : ℝ) (ht : t∈Icc D.left D.right) :
      (∫ s in D.left..t, (D.h10CoordinateDerivativeInternal u s : ℝ))=ψ (X t) := by
    have he : (∫ s in D.left..t, (D.h10CoordinateDerivativeInternal u s : ℝ))=∫ s in D.left..t,g s := by
      rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (hg'.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl)))
    rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (hg.intervalIntegrable ..),
      houtcome (Or.inl le_rfl),sub_zero]
  refine ⟨?_,(hFTC D.right ⟨D.left_lt_right.le,le_rfl⟩).trans (houtcome (Or.inr le_rfl))⟩
  filter_upwards [hv,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t hv' ht
  exact hv'.trans (hFTC t ⟨ht.1.le,ht.2.le⟩).symm

/-- Each physical H¹₀ function on the interval has a continuous
representative with both boundary values zero and the exact FTC on
every closed subinterval, using its actual coordinate weak gradient. -/
theorem SpatialInterval.h10_exists_coordinatePrimitive_internal
    [Fact (Bornology.IsBounded (D.openDomain : Set X₁))] (u : SpatialH10 n₁ D.openDomain) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc D.left D.right) ∧ v D.left=0 ∧ v D.right=0 ∧
      D.h10CoordinateValueInternal u =ᵐ[μD] v ∧
        ∀ a b, D.left≤a → a≤b → b≤D.right → v b-v a=∫ t in a..b, (D.h10CoordinateDerivativeInternal u t : ℝ) := by
  let f := fun v : SpatialH10 n₁ D.openDomain => (D.h10CoordinateValueInternal v,D.h10CoordinateDerivativeInternal v)
  have hclosed := (primitive_closed D).preimage (show Continuous f from
    D.h10CoordinateValueInternal.continuous.prodMk D.h10CoordinateDerivativeInternal.continuous)
  have hin : u ∈ closure {v : SpatialH10 n₁ D.openDomain | ∃ φ : SpatialTestFunction n₁ D.openDomain,
      (v.value.val,v.gradient n₁ D.openDomain)=spatialSmoothGraph n₁ D.openDomain φ} :=
    spatialH10_smoothGraph_dense n₁ D.openDomain u
  have hinc : {v : SpatialH10 n₁ D.openDomain | ∃ φ : SpatialTestFunction n₁ D.openDomain,
      (v.value.val,v.gradient n₁ D.openDomain)=spatialSmoothGraph n₁ D.openDomain φ} ⊆ f ⁻¹' {z : H × H | (z.1 =ᵐ[μD] fun t => ∫ s in D.left..t, (z.2 s : ℝ)) ∧
        (∫ s in D.left..D.right, (z.2 s : ℝ))=0} := by
    exact fun v ⟨φ,hφ⟩ => smooth_primitive D v φ hφ
  have hu := (closure_minimal hinc hclosed) hin
  let G := D.h10CoordinateDerivativeInternal u
  have hi : IntervalIntegrable (G : ℝ → ℝ) volume D.left D.right :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le D.left_lt_right.le).mpr ((Lp.memLp G).integrable (by norm_num))
  have hcont : ContinuousOn (fun b => ∫ t in D.left..b, (G t : ℝ)) (Icc D.left D.right) := by
    simpa only [uIcc_of_le D.left_lt_right.le] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  refine ⟨fun b => ∫ t in D.left..b, (G t : ℝ),hcont,intervalIntegral.integral_same,hu.2,hu.1,?_⟩
  intro a b ha hab hb
  have h1 := hi.mono_set (c:=D.left) (d:=a) (by rw [uIcc_of_le ha,uIcc_of_le D.left_lt_right.le]; exact Icc_subset_Icc le_rfl (hab.trans hb))
  have h2 := hi.mono_set (c:=a) (d:=b) (by rw [uIcc_of_le hab,uIcc_of_le D.left_lt_right.le]; exact Icc_subset_Icc ha hb)
  linarith only [intervalIntegral.integral_add_adjacent_intervals h1 h2]

end SpaceTimeOptimality.Optimality

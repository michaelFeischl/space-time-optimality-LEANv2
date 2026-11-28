module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauSlabPairingAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAmbientXInternal

/-! Global heat form on a genuine conforming graph trial, written with
its physical polynomial and dual time derivative on every slab. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ domain.openDomain

theorem oneDimGraphBilinear_slab_integrals_internal
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∀ (v : Lp V 2 (volume.restrict (Ioo 0 T.val))) (g : Fin Q.time.slabCount → ℝ → V),
      (∀ i, ⇑v =ᵐ[volume.restrict (Q.time.slab i)] g i) →
      let U := fun i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
      let x := oneDimRadauTrialAmbientX_internal domain roots T Q p k u
      heatAmbientGraphBilinearInternal n₁ domain.openDomain T (heatAmbientGraphPointInternal n₁ domain.openDomain T x) v =
        (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
          (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U i))).value.val (g i t).value.val) +
        (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ (PolynomialModule.eval t (U i)) (g i t)) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro v g hg U x
  let J := spatialH10ValueContinuousInternal n₁ domain.openDomain
  let A := spatialGelfandPivotCLMInternal n₁ domain.openDomain
  let d : Lp (SpatialH10Dual n₁ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)) := x.val.2.val.2
  let z : Lp V 2 (volume.restrict (Ioo 0 T.val)) := x.val.1
  have hf (i) : ⇑z =ᵐ[volume.restrict (Q.time.slab i)] fun t => PolynomialModule.eval t (U i) := by
    let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k u
    have hx : z=u.val.val := oneDimRadauTrialAmbientX_value_internal domain roots T Q p k u
    rw [hx]
    have ha := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k u f).mp rfl
    filter_upwards [ae_mono (Q.time.radauAdjoint_slab_measure_le_global_internal i) ha,ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Q.time.slab i))] with t ht hs
    have h := oneDimSlab_mem_global_internal Q i ⟨t,hs⟩
    exact (ht h).symm.trans ((oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose_spec.1.2.2 t ⟨hs.1.le,hs.2⟩ h)
  have hv := Q.time.sum_slab_inner_of_ae_internal z v _ g hf hg
  have hd := Q.time.sum_slab_dual_of_ae_internal n₁ domain.openDomain d v _ g
    (oneDimRadauTrialAmbientX_derivative_ae_internal domain roots T Q p k u) hg
  change inner ℝ (heatTimeRieszInverseInternal n₁ domain.openDomain T d+z) v = _
  rw [inner_add_left,heatTimeRieszInverse_pair_internal,← hd,← hv]
  congr 1

end SpaceTimeOptimality.Optimality

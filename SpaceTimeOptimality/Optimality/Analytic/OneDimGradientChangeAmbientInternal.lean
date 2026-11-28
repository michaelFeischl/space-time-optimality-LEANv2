module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAmbientXInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimTemporalIndicatorPerturbationInternal

/-! The physical temporal perturbation integral is the gradient component
of the genuine ambient graph energy of the difference trial. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimTrialGradientChange_le_ambient_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (Q U : OneDimSpaceTimeMesh domain roots tEnd)
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k)
    (v e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    e.val.val = v.val.val-u.val.val →
      (∫ t in Ioc 0 tEnd.val, oneDimTrialGradientChangeDensityInternal domain roots tEnd p k Q U u v t) ≤
        heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd
          (oneDimRadauTrialAmbientX_internal domain roots tEnd U p k e) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro he
  let n : {j : ℕ // 0<j} := ⟨1,Nat.zero_lt_one⟩
  let x := oneDimRadauTrialAmbientX_internal domain roots tEnd U p k e
  let R := oneDimRadauTrialContinuousRepresentative domain roots tEnd Q p k u
  let S := oneDimRadauTrialContinuousRepresentative domain roots tEnd U p k v
  let G := oneDimGradientCLM_internal domain
  let val : Lp (SpatialH10 n domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)) := x.val.1
  have hval : val = v.val.val-u.val.val := (oneDimRadauTrialAmbientX_value_internal domain roots tEnd U p k e).trans he
  have hR := (oneDimRadauTrialContinuousRepresentative_iff domain roots tEnd Q p k u R).mp rfl
  have hS := (oneDimRadauTrialContinuousRepresentative_iff domain roots tEnd U p k v S).mp rfl
  let g := oneDimTrialGradientChangeDensityInternal domain roots tEnd p k Q U u v
  have hI : (∫ t in Ioc 0 tEnd.val, g t) = ∫ t in Ioo 0 tEnd.val, ‖SpatialH10.gradient n domain.openDomain (val t)‖^2 := by
    rw [integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [hR,hS,Lp.coeFn_sub v.val.val u.val.val,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := tEnd.val))]
      with t hr hs hsub ht
    have hm : t ∈ Icc (0:ℝ) tEnd.val := ⟨ht.1.le,ht.2.le⟩
    change ‖G (S (projIcc 0 tEnd.val tEnd.property.le t))-G (R (projIcc 0 tEnd.val tEnd.property.le t))‖^2 = _
    have hz : val t = v.val.val t-u.val.val t := (congrArg (fun z : Lp (SpatialH10 n domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)) => z t) hval).trans hsub
    have hgz := (congrArg G hz).trans (G.map_sub _ _)
    rw [projIcc_of_mem _ hm,hr hm,hs hm,← hgz]
    exact congrArg (fun z => ‖z‖^2) (oneDimGradientCLM_internal_apply domain (val t))
  have hen := heatAmbientXSourceEnergyInternal_eq_gradient_integral n domain.openDomain tEnd x
  change (∫ t in Ioc 0 tEnd.val, g t) ≤ heatAmbientXSourceEnergyInternal n domain.openDomain tEnd x
  rw [hI,hen]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

end SpaceTimeOptimality.Optimality

module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphPhysicalSolutionInternal

/-! Existence and uniqueness of the original heat equation in all source
dimensions for every energy-space initial value, hence for all resolved data. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {t : ℝ // 0<t})
local notation "V" => SpatialH10 n Ω
local notation "H" => SpatialL2 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The constant-in-time spatial energy field is a genuine parabolic graph
lift of its H value and has zero weak time derivative. -/
theorem heatAmbientGraph_energyData_lift_internal (x : V) :
    ∃ w : HeatAmbientXFTCIntersection n Ω T,
      (heatAmbientGraphPointInternal n Ω T w).snd=x.value.val ∧ w.val.2.val.2=0 := by
  let K := spatialH10ValueContinuousInternal n Ω
  let J := (spatialGelfandPivotCLMInternal n Ω).comp K
  have hm : MemLp (fun _ : ℝ => x) 2 μT := memLp_const _
  let v := hm.toLp _
  let pv := heatTimePivotLpInternal n Ω T v
  have hp : (fun _ : ℝ => J x) =ᵐ[μT] (show Lp D 2 μT from pv) := by
    filter_upwards [hm.coeFn_toLp,heatTimePivotLpInternal_coeFn_ae_internal n Ω T v] with t ht hpt
    exact (congrArg J ht.symm).trans hpt.symm
  let pair : HeatBochnerH1VDualFTCPairs n Ω T := ⟨(pv,0),⟨fun _ => J x,continuousOn_const,hp,by
    intro s hs t ht
    rw [sub_self]
    have zeroOn (a b : ℝ) (ha : 0≤a) (hb : b≤T.val) (hab : a≤b) :
        (∫ t in a..b, (0 : Lp D 2 μT) t)=0 := by
      rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
      have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)
      exact (integral_congr_ae ((Lp.coeFn_zero (E:=D) (p:=2) (μ:=μT)).filter_mono (ae_mono hμ))).trans (integral_zero ..)
    change 0 = ∫ z in s..t, (0 : Lp D 2 μT) z
    rcases le_total s t with h|h
    · exact (zeroOn s t hs.1 ht.2 h).symm
    · rw [intervalIntegral.integral_symm]
      exact (congrArg Neg.neg (zeroOn t s ht.1 hs.2 h)).trans neg_zero |>.symm⟩⟩
  let w : HeatAmbientXFTCIntersection n Ω T := ⟨(v,pair),rfl⟩
  let g := heatAmbientAsWeakGraphInternal n Ω T w
  let C : C(Icc (0:ℝ) T.val,H) := ContinuousMap.const _ (K x)
  have hc : C=(heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T g).choose := by
    apply (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T g).choose_spec.2
    filter_upwards [hm.coeFn_toLp,heatWeakTimeGraphValueHInternal_ae n Ω T g] with t ht hpt
    intro _
    exact (congrArg K ht.symm).trans hpt.symm
  refine ⟨w,?_,rfl⟩
  change (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T g).choose ⟨0,le_rfl,T.property.le⟩=x.value.val
  rw [← hc]
  exact spatialH10ValueContinuousInternal_apply n Ω x

theorem heatAmbientGraph_energyData_existsUnique_internal (x : V) (d : Lp D 2 μT) :
    ∃! u : HeatAmbientXFTCIntersection n Ω T, (heatAmbientGraphPointInternal n Ω T u).snd=x.value.val ∧
      ∀ z : Lp V 2 μT, heatAmbientGraphBilinearInternal n Ω T (heatAmbientGraphPointInternal n Ω T u) z=
        heatTimeDualPairingInternal n Ω T d z := by
  obtain ⟨w,hw,_⟩ := heatAmbientGraph_energyData_lift_internal n Ω T x
  simpa only [hw] using heatAmbientGraph_existsUnique_solution_of_lift_internal n Ω T w d

end SpaceTimeOptimality.Optimality

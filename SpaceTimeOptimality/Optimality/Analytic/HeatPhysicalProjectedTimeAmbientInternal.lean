module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialFTCInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXFTCIntersection
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXSourceCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSmoothEnergyL2BoundInternal
public import Mathlib.Topology.Order.ProjIcc

/-! The actual multidimensional collocation trial and its physical piecewise
derivative determine a unique member of the ambient parabolic graph. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0<t}} (I : TimePartition T) (j : ℕ)
local notation "V" => SpatialH10 n Ω
local notation "H" => SpatialL2 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- For the actual continuous representative of any physical collocation solve,
the entire value and all local weak derivatives are realized in the same X field. -/
theorem heatPhysicalProjectedTime_ambient_existsUnique_internal
    (S A : Fin I.slabCount → Submodule ℝ V) (x₀ : V) (f : Lp H 2 μT)
    (P : Fin I.slabCount → PolynomialModule ℝ V)
    (h : HeatPhysicalProjectedTimeEquationInternal n Ω I j S A x₀ f P) :
    let u := (heatPhysicalProjectedTime_continuousRepresentative_internal n Ω I j S A x₀ f P h).choose
    let F := (spatialGelfandPivotCLMInternal n Ω).comp (spatialH10ValueContinuousInternal n Ω)
    ∃! X : HeatAmbientXFTCIntersection n Ω T,
      (⇑(show Lp V 2 μT from X.val.1) =ᵐ[μT] fun t => u (projIcc 0 T.val T.property.le t)) ∧
      ∀ i, ∀ᵐ t ∂volume.restrict (I.slab i), (show Lp D 2 μT from X.val.2.val.2) t =
        F (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i))) := by
  intro u F
  let U := fun t => u (projIcc 0 T.val T.property.le t)
  have hcont : Continuous U := u.continuous.comp continuous_projIcc
  have hmem : MemLp U 2 μT := by
    have hc := (heatContinuous_memLp_restrict_Ioc_internal U hcont T.val).mono_measure
      (Measure.restrict_mono_set volume (show Ioo (0:ℝ) T.val ⊆ Ioc 0 T.val from fun _ ht => ⟨ht.1,ht.2.le⟩))
    simpa using hc
  let v := hmem.toLp U
  have hv : ⇑v =ᵐ[μT] U := hmem.coeFn_toLp
  have hloc (i : Fin I.slabCount) (t : ℝ) (ht : t ∈ Icc (I.cut i.castSucc) (I.cut i.succ)) :
      U t=PolynomialModule.eval t (P i) := by
    have hs : t∈Icc 0 T.val := ⟨by rw [← I.cut_zero]; exact (I.cut_strictMono.monotone (Fin.zero_le _)).trans ht.1,
      by rw [← I.cut_last]; exact ht.2.trans (I.cut_strictMono.monotone (Fin.le_last _))⟩
    simpa only [U,projIcc_of_mem _ hs] using
      (heatPhysicalProjectedTime_continuousRepresentative_internal n Ω I j S A x₀ f P h).choose_spec.1 i t ht hs
  let : CompleteSpace D := by unfold SpatialH10Dual; infer_instance
  obtain ⟨d,hd,hftc⟩ := I.mapped_piecewisePolynomial_FTC_internal F P U hloc
  let pv := heatTimePivotLpInternal n Ω T v
  have hpv : (fun t => F (U t)) =ᵐ[μT] (show Lp D 2 μT from pv) := by
    filter_upwards [hv,heatTimePivotLpInternal_coeFn_ae_internal n Ω T v] with t ht hpt
    exact (congrArg F ht.symm).trans hpt.symm
  let pair : HeatBochnerH1VDualFTCPairs n Ω T :=
    ⟨(pv,d),⟨fun t => F (U t),(F.continuous.comp hcont).continuousOn,hpv,hftc⟩⟩
  refine ⟨⟨(v,pair),rfl⟩,⟨hv,hd⟩,?_⟩
  intro X hX
  have he : X.val.1=v := Lp.ext (hX.1.trans hv.symm)
  apply Subtype.ext
  exact Prod.ext he (heatAmbientXFTCIntersection_pair_unique_internal n Ω T v X.val.2 pair
    (X.property.trans (congrArg (heatTimePivotLpInternal n Ω T) he)) rfl)

end SpaceTimeOptimality.Optimality

/- Copyright (c) 2026. All rights reserved. -/
module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFullSlabIndicator
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeAdmissible
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialGraphEnergy
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECollectiveSpatialGraphInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFullSlabIndicatorInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeDerivativeEnergyInternal

/-! The registered provider for physical slab-estimator perturbation.
The spatial bound and the degree-only Radau channel are combined before
any time horizon, partition, trial or load is introduced. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality.Provider

/-- Uniform perturbation of the complete physical slab indicator on the
whole source Y_I, with the same original load and no incoming trace condition. -/
theorem planeNVB_slab_estimator_perturbation :
    ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
      (p : {q : ℕ // 1≤q}) (j : ℕ)
      (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}),
      ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (I₀ : TimePartition T)
        (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (hP : P.IsAdmissibleInternal Cg Cr)
        (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ P.time)
        (i : Fin P.time.slabCount)
        (B D : planeNVBSlabFETrialInternal P.time P.spatial p ⟨j+2,Nat.le_add_left 2 j⟩ i)
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f),
        let U := PolynomialModule.map ℝ
          (planeNVBConformingFESubmoduleInternal p (P.spatial i)).subtype (B-D).val
        let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp
          (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        |Real.sqrt (planeNVBFEFullSlabIndicatorSqInternal I₀ P.time j hI P.spatial p i B f hf).val -
          Real.sqrt (planeNVBFEFullSlabIndicatorSqInternal I₀ P.time j hI P.spatial p i D f hf).val| ≤
          C * Real.sqrt (oneDimDirichletPolynomialEnergyInternal
            (P.time.cut i.castSucc) (P.time.cut i.succ) J U) :=
by
  intro Ω r a hΩ p j Cg Cr
  obtain ⟨Cx,hCx,spatialBound⟩ :=
    a.feCollectiveSpatial_graph_internal p ⟨j+2,Nat.le_add_left 2 j⟩ Cr
  let Ct := Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1))
  have hsum : 0 < Ct^2+Cx := add_pos_of_nonneg_of_pos (sq_nonneg Ct) hCx
  refine ⟨Real.sqrt (Ct^2+Cx),Real.sqrt_pos.mpr hsum,?_⟩
  intro T I₀ P hP hI i B D f hf U J
  let b := P.time.cut i.castSucc
  let c := P.time.cut i.succ
  let hab := P.time.cut_strictMono i.castSucc_lt_succ
  let X := heatPolynomialModule_evalLp_Ioc_internal b c hab U
  let G := heatPolynomialModule_evalLp_Ioc_internal b c hab
    (PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) U)
  let energy := oneDimDirichletPolynomialEnergyInternal b c J U
  have hmap :
      planeNVBFETimeAmbientPolynomialInternal P.time j P.spatial p i B -
        planeNVBFETimeAmbientPolynomialInternal P.time j P.spatial p i D = U := by
    change PolynomialModule.map ℝ
        (planeNVBConformingFESubmoduleInternal p (P.spatial i)).subtype B.val -
      PolynomialModule.map ℝ
        (planeNVBConformingFESubmoduleInternal p (P.spatial i)).subtype D.val =
      PolynomialModule.map ℝ
        (planeNVBConformingFESubmoduleInternal p (P.spatial i)).subtype (B.val-D.val)
    exact (map_sub _ B.val D.val).symm
  have hgradient : ‖G‖=‖X‖ :=
    planeNVBFEGradient_polynomialLp_norm_internal P.time P.spatial p
      ⟨j+2,Nat.le_add_left 2 j⟩ i (B-D)
  have hvalue : ‖X‖^2 ≤ energy := by
    rw [oneDimDirichletPolynomial_evalLp_sq_internal b c hab U]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _))
  have hspatial :
      (planeNVBFECollectiveSpatialIndicatorSqInternal P.time P.spatial p
        ⟨j+2,Nat.le_add_left 2 j⟩ i (B-D) 0).val ≤ Cx*energy :=
    spatialBound P Cg hP i (B-D)
  have hchannel := planeNVBFEFullSlabIndicator_channelPerturbation_internal
    I₀ P.time j hI P.spatial p i B D f hf
  dsimp only at hchannel
  rw [hmap] at hchannel
  change _ ≤ Real.sqrt ((Ct*‖G‖)^2+
    (planeNVBFECollectiveSpatialIndicatorSqInternal P.time P.spatial p
      ⟨j+2,Nat.le_add_left 2 j⟩ i (B-D) 0).val) at hchannel
  rw [hgradient] at hchannel
  have htemporal : (Ct*‖X‖)^2 ≤ Ct^2*energy := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hvalue (sq_nonneg Ct)
  calc
    _ ≤ Real.sqrt ((Ct*‖X‖)^2+
        (planeNVBFECollectiveSpatialIndicatorSqInternal P.time P.spatial p
          ⟨j+2,Nat.le_add_left 2 j⟩ i (B-D) 0).val) := hchannel
    _ ≤ Real.sqrt (Ct^2*energy+Cx*energy) :=
      Real.sqrt_le_sqrt (add_le_add htemporal hspatial)
    _ = Real.sqrt (Ct^2+Cx)*Real.sqrt energy := by
      rw [← add_mul,Real.sqrt_mul hsum.le]

end SpaceTimeOptimality.Optimality.Provider

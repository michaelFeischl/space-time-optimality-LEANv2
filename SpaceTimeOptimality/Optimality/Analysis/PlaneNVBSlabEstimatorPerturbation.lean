module
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFullSlabIndicator
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeAdmissible
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialGraphEnergy
import SpaceTimeOptimality.Optimality.Providers.PlaneNVBSlabEstimatorPerturbation

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- The source slab estimator is uniformly Lipschitz in its actual local
V/V* graph norm, on all admissible planar NVB meshes and all source Y_I trials. -/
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

by exact SpaceTimeOptimality.Optimality.Provider.planeNVB_slab_estimator_perturbation

end SpaceTimeOptimality.Optimality


module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBShiftedSolutionGraphInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedAlternateGalerkinInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientFunctionalPairingInternal

/-! One common initial lifting puts the actual planar solutions in the
homogeneous trial spaces and gives their actual shifted alternate equations. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
  {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- The same X is fixed before all meshes and all loads. The shifted actual
solution belongs to the full homogeneous graph trial and satisfies the
ordinary heat form against every actual alternate test. -/
theorem PlaneNVBSpaceTimeMeshV2.shiftedAlternateGalerkin_internal
    (P : SpaceTime) (k : {m : ℕ // 2 ≤ m}) (p : {d : ℕ // 1 ≤ d})
    (x : V₂)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩)) :
    let b := P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ
    ∃ X : HeatAmbientXFTCIntersection n₂ Ω T,
      ((show Lp V₂ 2 μT from X.val.1) =ᵐ[μT] fun t => max (1 - t / b) 0 • x) ∧
      heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
        (heatAmbientAsWeakGraphInternal n₂ Ω T X) = x.value.val ∧
      let G := (show Lp (SpatialH10Dual n₂ Ω) 2 μT from X.val.2.val.2) +
        (heatVariationalLaplacianInternal n₂ Ω).compLp X.val.1
      ∀ (Q : SpaceTime)
        (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
        (f : Lp (SpatialL2 n₂ Ω) 2 μT),
        let hxQ := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k reach p hx
        let u := planeNVBSelectedAmbientXInternal Q.time Q.spatial (k.val - 2) p x hxQ f
        let d := (planeNVBSelectedAlternateGalerkin_internal Q.time Q.spatial
          (k.val - 2) p x hxQ f).choose
        let D := Q.time.radauAdjointTestSpaceInternal (k.val - 2)
          (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
          (fun i => planeNVBConformingFESubmoduleInternal p
            (planeNVBReducedSpatialInternal Q.time Q.spatial i))
        let z := heatAmbientGraphPointInternal n₂ Ω T u - heatAmbientGraphPointInternal n₂ Ω T X
        z ∈ Q.homogeneousGraphTrialInternal p k ∧
          ∀ v : D, heatAmbientGraphBilinearInternal n₂ Ω T z v.val =
            heatTimeDualPairingInternal n₂ Ω T (d - G) v.val := by
  intro b
  have lift := P.shiftedSelectedSolution_graphTrial_internal k p x hx
  let X := lift.choose
  have hX := lift.choose_spec
  refine ⟨X, hX.1, hX.2.1, ?_⟩
  intro G Q reach f hxQ u d D z
  refine ⟨hX.2.2 Q reach f, ?_⟩
  intro v
  have hu := (planeNVBSelectedAlternateGalerkin_internal Q.time Q.spatial
    (k.val - 2) p x hxQ f).choose_spec.1.2 v
  have hw := heatAmbientGraph_functional_pair_internal n₂ Ω T X v.val
  have difference : heatAmbientGraphBilinearInternal n₂ Ω T z v.val =
      heatTimeDualPairingInternal n₂ Ω T d v.val -
        heatTimeDualPairingInternal n₂ Ω T G v.val := by
    change (heatAmbientGraphBilinearInternal n₂ Ω T
      (heatAmbientGraphPointInternal n₂ Ω T u - heatAmbientGraphPointInternal n₂ Ω T X)) v.val = _
    rw [map_sub, ContinuousLinearMap.sub_apply, hu, hw]
  apply difference.trans
  rw [← heatTimeRieszInverse_pair_internal, ← heatTimeRieszInverse_pair_internal,
    ← heatTimeRieszInverse_pair_internal, map_sub, inner_sub_left]

end SpaceTimeOptimality.Optimality

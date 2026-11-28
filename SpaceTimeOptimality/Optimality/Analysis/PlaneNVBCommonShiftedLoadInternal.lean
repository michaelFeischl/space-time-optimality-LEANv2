module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedLoadProjectionInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBShiftedAlternateGalerkinInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFirstSlabLiftingFunctionalInternal

/-! Every reachable planar solve uses the actual time projection of one
common full-dual shifted forcing, with the same homogeneous graph equation. -/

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

private theorem ambient_eq (X Y : HeatAmbientXFTCIntersection n₂ Ω T)
    (h : X.val.1 = Y.val.1) : X = Y := by
  apply Subtype.ext
  exact Prod.ext h (heatAmbientXFTCIntersection_pair_unique_internal n₂ Ω T X.val.1
    X.val.2 Y.val.2 X.property
    (Y.property.trans (congrArg (heatTimePivotLpInternal n₂ Ω T) h.symm)))

/-- One mesh-independent full-dual forcing yields every projected shifted
load. The actual shifted solve is in the homogeneous graph trial and solves
the common form against all alternate temporal tests, with initial component zero. -/
theorem PlaneNVBSpaceTimeMeshV2.commonShiftedLoad_galerkin_internal
    (P : SpaceTime) (k : {m : ℕ // 2 ≤ m}) (p : {d : ℕ // 1 ≤ d})
    (x : V₂)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩)) :
    letI := spatialH10DualRieszInnerInternal n₂ Ω
    letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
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
          (k.val - 2) p x hxQ f).choose - G
        let g := (spatialGelfandPivotCLMInternal n₂ Ω).compLp f - G
        let D := Q.time.radauAdjointTestSpaceInternal (k.val - 2)
          (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
          (fun i => planeNVBConformingFESubmoduleInternal p
            (planeNVBReducedSpatialInternal Q.time Q.spatial i))
        let z := heatAmbientGraphPointInternal n₂ Ω T u - heatAmbientGraphPointInternal n₂ Ω T X
        z ∈ Q.homogeneousGraphTrialInternal p k ∧
          (∀ v : D, heatAmbientGraphBilinearInternal n₂ Ω T z v.val =
            heatTimeDualPairingInternal n₂ Ω T d v.val) ∧
          ∀ i : Fin Q.time.slabCount,
            let hlo : 0 ≤ Q.time.cut i.castSucc := by
              rw [← Q.time.cut_zero]
              exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
            let hhi : Q.time.cut i.succ ≤ T.val := by
              rw [← Q.time.cut_last]
              exact Q.time.cut_strictMono.monotone (Fin.le_last _)
            let R := heatSubintervalL2RestrictInternal (E := SpatialH10Dual n₂ Ω) hlo hhi
            R d = heatHilbertSlabPolynomialProjection_internal k.val
              (Q.time.cut i.castSucc) (Q.time.cut i.succ)
              (Q.time.cut_strictMono i.castSucc_lt_succ) (R g) := by
  classical
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  intro b
  have lift := P.firstSlabRamp_functional_internal k p x hx
  let X := lift.choose
  have hX := lift.choose_spec
  have shifted := P.shiftedAlternateGalerkin_internal k p x hx
  let Y := shifted.choose
  have hY := shifted.choose_spec
  have hYX : Y = X := ambient_eq Y X (Lp.ext (hY.1.trans hX.1.symm))
  change shifted.choose = X at hYX
  refine ⟨X, hX.1, hX.2.1, ?_⟩
  intro G Q reach f hxQ u d g D z
  have heq := hY.2.2 Q reach f
  rw [hYX] at heq
  refine ⟨heq.1, heq.2, ?_⟩
  intro i hlo hhi R
  let d₀ := (planeNVBSelectedAlternateGalerkin_internal Q.time Q.spatial
    (k.val - 2) p x hxQ f).choose
  let J := spatialGelfandPivotCLMInternal n₂ Ω
  let π := heatHilbertSlabPolynomialProjection_internal (E := SpatialH10Dual n₂ Ω)
    k.val (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ)
  have repr := hX.2.2 Q reach
  have hG : π (R G) = R G := repr.choose_spec.2.2 i
  have hd := planeNVBSelectedAlternateLoad_projection_internal Q.time Q.spatial
    (k.val - 2) p x hxQ f i hlo hhi
  have hk : k.val - 2 + 2 = k.val := Nat.sub_add_cancel k.property
  simp only [hk] at hd
  change R (d₀ - G) = π (R (J.compLp f - G))
  have hs₁ : R (d₀ - G) = R d₀ - R G := heatSubintervalL2Restrict_sub_internal hlo hhi d₀ G
  have hs₂ : R (J.compLp f - G) = R (J.compLp f) - R G :=
    heatSubintervalL2Restrict_sub_internal hlo hhi (J.compLp f) G
  rw [hs₁, hs₂, map_sub, hG]
  exact congrArg (· - R G) (hd.trans (congrArg π
    (heatPivot_global_restrict_internal n₂ Ω T Q.time f i hlo hhi).symm))

end SpaceTimeOptimality.Optimality

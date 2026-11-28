module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialPatchMassInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadRefinementInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialRegularEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedGraphPointInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBStrictMarkedHistoriesInternal

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The cited companion A1x/A2x estimates on one fixed planar refinement family.
The same two constants precede every projector bound, horizon, grading,
mesh, patch and load. The original current-slab weak H¹ assumption and the
actual active/reduced projector sites are retained at both levels. -/
def PlaneNVBCitedSpatialEligibleRegularEstimatesInternal
    (Ω : Opens NVBPlane) (r : ℕ) (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n}) (Cr : {c : ℝ // 0 < c}) : Prop :=
  letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a.property.1.2.1⟩
  ∃ Λ1 Λ2 : ℝ, 0 < Λ1 ∧ 0 < Λ2 ∧
  ∀ (Cstb : {c : ℝ // 0<c}) {T : {t : ℝ // 0 < t}} (Cg : {c : ℝ // 1 ≤ c})
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (_hP : P.IsAdmissibleInternal Cg Cr)
    (Q : P.ComparisonMeshInternal ⟨j + 2, Nat.le_add_left 2 j⟩ Cg Cr)
    (_hprojP : P.UsesMassProjectorStabilityInternal p Cstb)
    (_hprojQ : Q.val.UsesMassProjectorStabilityInternal p Cstb)
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hxP : x ∈ planeNVBConformingFESpace p
      (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (_hfCurrent : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T P.time f),
    let reach := Q.property.1
    let hxQ := P.first_fe_of_reachable_internal ⟨j + 2, Nat.le_add_left 2 j⟩ reach p hxP
    let d := ‖planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f -
      planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖
    ∀ S : Finset P.PrismTagInternal,
      Real.sqrt (P.spatialPatchMassInternal Q.val reach j p x hxQ f S) -
        Real.sqrt (∑ b ∈ S,
          (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val) ≤
        Λ1 * d ∧
      ((∀ b ∈ S, ∀ q : Q.val.PrismTagInternal,
          P.IsPrismParentInternal Q.val b q →
          let z := (P.spatial b.1).val.leafNodes.get b.2
          let D := planeNVBReducedSpatialInternal P.time P.spatial b.1
          let old := D.val.leafNodes.get
            (planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2)
          PlaneNVBTree.isInternalAt ((Q.val.spatial q.1).val.refinement z.root) z.path ∧
            PlaneNVBTree.isInternalAt
              ((planeNVBReducedSpatialInternal Q.val.time Q.val.spatial q.1).val.refinement old.root)
              old.path) →
        Real.sqrt (P.spatialPatchMassInternal Q.val reach j p x hxQ f S) -
          Real.sqrt (Real.sqrt (1 / 2 : ℝ)) *
            Real.sqrt (∑ b ∈ S,
              (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val) ≤
          Λ2 * d)


/-- On a source family with the same projector bound on every spatial mesh,
the actual active/reduced use sites are discharged inside the application. -/
theorem planeNVBCitedSpatialRegular_of_eligible_internal
    (Ω : Opens NVBPlane) (r : ℕ) (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (j : ℕ) (p : {n : ℕ // 1≤n}) (Cr : {c : ℝ // 0<c})
    (Cstb : {c : ℝ // 0<c})
    (cited : PlaneNVBCitedSpatialEligibleRegularEstimatesInternal Ω r a j p Cr) :
    letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a.property.1.2.1⟩
    (∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      M.FullMassProjectorStabilityAtInternal p Cstb) →
    PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a j p Cr := by
  letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a.property.1.2.1⟩
  intro hproj
  obtain ⟨Λ1,Λ2,hΛ1,hΛ2,h⟩ := cited
  refine ⟨Λ1,Λ2,hΛ1,hΛ2,?_⟩
  intro T Cg P hP Q x hx f hf
  have hpP : P.UsesMassProjectorStabilityInternal p Cstb := fun i =>
    ⟨hproj (P.spatial i),hproj (planeNVBReducedSpatialInternal P.time P.spatial i)⟩
  have hpQ : Q.val.UsesMassProjectorStabilityInternal p Cstb := fun i =>
    ⟨hproj (Q.val.spatial i),hproj (planeNVBReducedSpatialInternal Q.val.time Q.val.spatial i)⟩
  exact h Cstb Cg P hP Q hpP hpQ x hx f hf

end SpaceTimeOptimality.Optimality

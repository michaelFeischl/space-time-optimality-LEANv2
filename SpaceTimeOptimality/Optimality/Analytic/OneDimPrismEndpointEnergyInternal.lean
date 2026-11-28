module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSpatialIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeightedEndpointPartitionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauRefinedResidualInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauRefinedSlabJumpInternal

/-! The physical spatial estimator as a sum of endpoint-weighted Bochner energies
on an actual slab, for a cell residual and for its eligible face jumps. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {tEnd : {t : ℝ // 0 < t}}

/-- Weighted energy of a single volume residual or signed face field, using
the same endpoint complement in both applications. The coefficients carry
the relevant first or second powers of the physical lengths. -/
@[expose] noncomputable def TimePartition.weightedEndpointEnergyInternal
    (P : TimePartition tEnd) (i : Fin P.slabCount) (k : ℕ) (a b : ℝ)
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (g : Lp Z 2 (volume.restrict (P.slab i))) : ℝ :=
  a*‖g‖^2+(b-a)*‖P.endpointComplementProjection i k Z g‖^2

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
  (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k)
  (i : Fin Q.time.slabCount) (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells})

/-- The exact squared spatial indicator of any trial on one prism. -/
theorem oneDimRadauSpatialIndicatorSq_eq_weighted_internal
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    let h := T.val.right-T.val.left
    let C := (Q.reducedCellInternal i T).val
    let H := C.right-C.left
    let X := (Q.spatial i).cellInteriorFaceCoordinates T
    let J := fun x : X => oneDimRadauFaceJumpOnSlabInternal domain roots tEnd Q p k u i
      ⟨x.val,((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots _ T x.val).mp x.property).1⟩
    (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd Q p k u i T f).val =
      Q.time.weightedEndpointEnergyInternal i k.val (h^2) (H^2)
        (oneDimRadauPrismResidualInternal domain roots tEnd Q p k u i T f) +
      ∑ x : X, Q.time.weightedEndpointEnergyInternal i k.val h H (J x) := by
  simpa only [SpatialInterval.oneDimClosedCell_volume_toReal,TimePartition.weightedEndpointEnergyInternal]
    using oneDimRadauSpatialIndicatorSqInternal_eq domain roots tEnd Q p k u i T f

/-- For fixed field and slab, each physical size coefficient can be increased
separately. -/
theorem TimePartition.weightedEndpointEnergy_mono_internal (P : TimePartition tEnd)
    (i : Fin P.slabCount) (k : ℕ) {a b A B : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (g : Lp Z 2 (volume.restrict (P.slab i))) (ha : a ≤ A) (hb : b ≤ B) :
    P.weightedEndpointEnergyInternal i k a b g ≤ P.weightedEndpointEnergyInternal i k A B g :=
  heatEndpoint_weighted_mono_internal (P.cut_strictMono i.castSucc_lt_succ) k ha hb g

end SpaceTimeOptimality.Optimality

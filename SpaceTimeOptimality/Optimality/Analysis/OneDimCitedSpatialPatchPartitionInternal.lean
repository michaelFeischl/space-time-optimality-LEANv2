module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimNestedSpatialMassInternal

/-! Physical partition of a fine spatial estimator into descendant patches of
an arbitrary old prism set and its complement. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimCitedSpatial_patch_partition_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (P U : OneDimSpaceTimeMesh domain roots tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (href : P.Reachable k U)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (M : Finset P.PrismTag) :
    (∑ q : U.PrismTag, oneDimRadauPrismTagSqInternal U p k v f q) =
      (oneDimRadauSpatialDescendantPatchInternal P U p k v f M) ^ 2 +
        (oneDimRadauSpatialDescendantPatchInternal P U p k v f Mᶜ) ^ 2 := by
  classical
  rw [oneDimRadauSpatialDescendantPatch_sq_internal p k v f href M,
    oneDimRadauSpatialDescendantPatch_sq_internal p k v f href Mᶜ]
  let after : P.PrismTag → ℝ := fun t =>
    ∑ j : U.time.descendantSlabsInternal P.time t.1,
      oneDimRadauDescendantSlabSpatialSqInternal U p k v j.val
        (P.cellAtPrismTagInternal t).val f
  change (∑ q : U.PrismTag, oneDimRadauPrismTagSqInternal U p k v f q) =
    (∑ t ∈ M, after t) + ∑ t ∈ Mᶜ, after t
  rw [M.sum_add_sum_compl after]
  exact (oneDimRadauSpatialDescendantSum_total_internal P U p k href v f).symm

end SpaceTimeOptimality.Optimality

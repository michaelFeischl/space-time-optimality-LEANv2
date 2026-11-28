module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimNestedSpatialEstimatorReductionInternal

/-! Accounting of the interval fixed-trial spatial mass on a full nested step. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  {P U : OneDimSpaceTimeMesh domain roots tEnd}
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
  (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k)
  (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))

/-- Squaring the physical descendant-patch indicator recovers the sum charged
to the prescribed old prism tags. -/
theorem oneDimRadauSpatialDescendantPatch_sq_internal (href : P.Reachable k U) (M : Finset P.PrismTag) :
    (oneDimRadauSpatialDescendantPatchInternal P U p k v f M)^2 =
      ∑ t ∈ M, ∑ j : U.time.descendantSlabsInternal P.time t.1,
        oneDimRadauDescendantSlabSpatialSqInternal U p k v j.val (P.cellAtPrismTagInternal t).val f := by
  classical
  have h := oneDimRadauSpatialDescendantSum_patch_internal P U p k href v f M
  exact (Real.sq_sqrt (Finset.sum_nonneg (fun s _ =>
    (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd U p k v s.1 (U.cellAtPrismTagInternal s) f).property))).trans h.symm

/-- For a full nested step, the total squared spatial estimator of the fixed
trial loses at least half the old spatial mass of the marked prisms. -/
theorem oneDimRadauSpatial_nested_fixedTrial_mass_internal
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c}) (hadm : P.IsAdmissible Cgrad CrCFL)
    (Mt : Finset (Fin P.time.slabCount)) (Mx : Finset P.PrismTag)
    (hOut : P.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U) (href : P.Reachable k U)
    (he : v.val.val = u.val.val) :
    (∑ s : U.PrismTag, oneDimRadauPrismTagSqInternal U p k v f s) +
      (1/2 : ℝ)*(∑ t ∈ Mx, oneDimRadauPrismTagSqInternal P p k u f t) ≤
        ∑ t : P.PrismTag, oneDimRadauPrismTagSqInternal P p k u f t := by
  classical
  let old := oneDimRadauPrismTagSqInternal P p k u f
  let after := fun t : P.PrismTag => ∑ j : U.time.descendantSlabsInternal P.time t.1,
    oneDimRadauDescendantSlabSpatialSqInternal U p k v j.val (P.cellAtPrismTagInternal t).val f
  have oldpos (M : Finset P.PrismTag) : 0 ≤ ∑ t ∈ M, old t :=
    Finset.sum_nonneg fun t _ => (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd P p k u t.1 (P.cellAtPrismTagInternal t) f).property
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (oneDimRadauSpatial_fixedTrial_monotone_internal p k u v f href he Mxᶜ) 2
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (oneDimRadauSpatial_fixedTrial_marked_internal p k u v f
    Cgrad CrCFL hadm Mt Mx hOut href he Mx (Finset.Subset.refl _)) 2
  have hun : (∑ t ∈ Mxᶜ, after t) ≤ ∑ t ∈ Mxᶜ, old t :=
    ((oneDimRadauSpatialDescendantPatch_sq_internal p k v f href Mxᶜ).symm.le.trans h₁).trans_eq
      (Real.sq_sqrt (oldpos _))
  have hmarked : (∑ t ∈ Mx, after t) ≤ (1/2:ℝ)*∑ t ∈ Mx, old t := by
    apply ((oneDimRadauSpatialDescendantPatch_sq_internal p k v f href Mx).symm.le.trans h₂).trans_eq
    exact (mul_pow _ _ 2).trans (congrArg₂ (· * ·)
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)) (Real.sq_sqrt (oldpos _)))
  rw [← oneDimRadauSpatialDescendantSum_total_internal P U p k href v f]
  change (∑ t, after t) + (1/2:ℝ)*(∑ t ∈ Mx, old t) ≤ ∑ t, old t
  rw [← Mx.sum_add_sum_compl after,← Mx.sum_add_sum_compl old]
  linarith only [hun,hmarked]

end SpaceTimeOptimality.Optimality

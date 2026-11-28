module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimNestedSpatialMassInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelNestedStepInternal

/-! Actual marked interval step with the selected coarse solution and its
measured spatial mass on the accepted source mesh. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Q₀ : OneDimSpaceTimeMesh domain roots tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
  (Q : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL Q₀)
  (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd Q₀ load)

/-- For each legal mark at positive estimator there is an actual proper
admissible successor, and on it the spatial mass of the original selected
solver loses at least half of the measured old spatial mark. -/
theorem oneDimModel_nestedStep_spatialMassReduction_internal
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun q => (η (.inr q)).val) θ.val M) :
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀
    let η := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
    ∃ U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL Q₀,
      Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k, v.val.val = u.val.val ∧
        (∑ s : U.val.PrismTag, oneDimRadauPrismTagSqInternal U.val p k v load s) +
          (1/2:ℝ)*(∑ t ∈ M.toRight, (η (.inr t)).val) ≤ ∑ t : Q.val.PrismTag, (η (.inr t)).val := by
  intro u η
  obtain ⟨U,⟨hOut,href,hne⟩,_⟩ := oneDimModel_existsUnique_proper_nestedStep_internal domain roots tEnd p k Cgrad CrCFL
    Q₀ hQ₀ Q load u₀ hload θ M hpos hm
  obtain ⟨v,he,_⟩ := oneDimRadauTrial_existsUnique_on_refinement_internal p k href u
  exact ⟨U,hOut,href,hne,v,he,oneDimRadauSpatial_nested_fixedTrial_mass_internal p k u v load Cgrad CrCFL
    Q.property.2 M.toLeft M.toRight hOut href he⟩

end SpaceTimeOptimality.Optimality

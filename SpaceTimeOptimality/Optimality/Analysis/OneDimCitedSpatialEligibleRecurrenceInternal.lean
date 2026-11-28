module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialRecurrenceInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialEligibleInternal

/-! Apply the mesh-uniform cited spatial estimates only where the source
data and both actual projection-site stability premises are available. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The conditional recurrence on an actual legal marked output, with
resolved initial finite-element H₀¹ data and one common physical projector
bound for the old and new active/reduced meshes. The cited spatial
proposition remains an explicit, unasserted input. -/
theorem oneDimCitedSpatial_markedOutput_eligible_recurrence_internal
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Λ1 Λ2 : ℝ)
    (hCited : OneDimCitedSpatialEligibleEstimatesInternal p k CrCFL Λ1 Λ2)
    (Cstb : {c : ℝ // 0 < c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (h₀ : u₀ ∈ oneDimConformingFESpace domain roots p
      (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd P load)
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots tEnd p k
      Cgrad CrCFL P hP Q load u₀.value.val hload)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀.value.val hload
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val)
        (fun q => (η (.inr q)).val) θ.val M)
    (U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (hOut : Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val)
    (hProjQ : OneDimUniformCitedUsedProjectorsInternal p Cstb Q.val)
    (hProjU : OneDimUniformCitedUsedProjectorsInternal p Cstb U.val) :
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let η := fun A => oneDimRadauModelEstimatorInternal domain roots tEnd p k
      Cgrad CrCFL P hP A load u₀.value.val hload
    let sol := fun A => oneDimRadauSolution domain roots tEnd p k
      Cgrad CrCFL P hP A load u₀.value.val
    let a := (1 + θ.val / 4) * (1 - θ.val / 2)
    0 < a ∧ a < 1 ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k,
        e.val.val = (sol U).val.val - (sol Q).val.val ∧
        (η U) ^ 2 ≤ a * (η Q) ^ 2 +
          (1 + 4 / θ.val) *
            (4 * (k.val : ℝ) / (2 * (k.val : ℝ) - 1) + Λ1 ^ 2 + Λ2 ^ 2) *
              heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩
                domain.openDomain tEnd
                (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e) := by
  obtain ⟨W,hW,href,_⟩ := Q.val.exists_nestedMarkedRefinement_internal
    k Cgrad CrCFL Q.property.2 M.toLeft M.toRight
  have hWU := (Q.val.existsUnique_nestedMarkedOutput_internal
    k Cgrad CrCFL M.toLeft M.toRight).unique hW hOut
  subst W
  exact oneDimCitedSpatial_markedOutput_recurrence_internal
    domain roots tEnd p k Cgrad CrCFL Λ1 Λ2 hCited.1 hCited.2.1
    P hP Q load u₀.value.val hload θ M hpos hm U hOut
    (fun e he => hCited.2.2 Cstb domain roots tEnd Cgrad P hP Q U href
      hProjQ hProjU u₀ h₀ load hload e he)

end SpaceTimeOptimality.Optimality

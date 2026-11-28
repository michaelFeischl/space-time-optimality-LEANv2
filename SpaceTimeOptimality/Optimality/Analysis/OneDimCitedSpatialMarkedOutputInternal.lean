module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialBoundsInternal

/-! Apply the unasserted source A2x citation to the proved strict-descendant
geometry of every legal one-dimensional marked output. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The source A2x inequality, conditional on its exact cited estimate,
applies to any legal marked output and all its marked old prisms. No grading
condition or tie rule is imposed on the output. -/
theorem oneDimCitedSpatialA2x_markedOutput_internal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (CrCFL : {c : ℝ // 0 < c}) (Λ2 : ℝ)
    (hA2 : OneDimCitedSpatialA2xInternal p k CrCFL Λ2)
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Cgrad : {c : ℝ // 1 ≤ c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (href : Q.val.Reachable k U.val)
    (Mt : Finset (Fin Q.val.time.slabCount)) (Mx : Finset Q.val.PrismTag)
    (hOut : Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U.val)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k)
    (he : e.val.val =
      (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀).val.val -
        (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀).val.val) :
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    oneDimRadauSpatialDescendantPatchInternal Q.val U.val p k
      (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀) load Mx -
      Real.sqrt (1/2 : ℝ) *
        Real.sqrt (∑ q ∈ Mx, oneDimRadauPrismTagSqInternal Q.val p k
          (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀) load q) ≤
      Λ2 * Real.sqrt (heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩
        domain.openDomain tEnd
        (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e)) := by
  have hstrict : Q.val.StrictSpatialDescendantsOnPatchInternal U.val Mx :=
    Q.val.nestedOutput_strictSpatialDescendants_internal U.val k Cgrad CrCFL Q.property.2 Mt Mx hOut
  exact hA2.2 domain roots tEnd Cgrad P hP Q U href load u₀ Mx e he hstrict

end SpaceTimeOptimality.Optimality

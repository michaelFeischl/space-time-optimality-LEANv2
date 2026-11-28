module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialStrictDescendantsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimNestedSpatialEstimatorReductionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSolution
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAmbientXInternal

/-! Exact one-dimensional specialization of the companion's A1x/A2x bounds.
These are **unasserted citation predicates**, not axioms or proved theorems.
Their constants are fixed before the domain, initial mesh, all admissible
comparison meshes, load, initial value, and patch are quantified. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Unasserted source A1x: one-sided stability for every physical descendant
patch of every admissible reachable pair, with the same actual data and the
two selected Radau solutions. The graph defect is the actual X energy of
their constructed fine-space difference. -/
def OneDimCitedSpatialA1xInternal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (CrCFL : {c : ℝ // 0 < c}) (Λ1 : ℝ) : Prop :=
  0 < Λ1 ∧
  ∀ (domain : SpatialInterval) (roots : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Cgrad : {c : ℝ // 1 ≤ c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (_href : Q.val.Reachable k U.val)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (M : Finset Q.val.PrismTag)
    (e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k),
    e.val.val =
      (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀).val.val -
        (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀).val.val →
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    oneDimRadauSpatialDescendantPatchInternal Q.val U.val p k
      (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀) load M -
      Real.sqrt (∑ q ∈ M, oneDimRadauPrismTagSqInternal Q.val p k
        (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀) load q) ≤
      Λ1 * Real.sqrt (heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩
        domain.openDomain tEnd
        (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e))

/-- Unasserted source A2x: reduction by exactly `2^(-1/(2n))=1/√2` in
dimension one, conditional solely on the genuine strict first-bisection
descent of both old `T` and old outgoing `T⁺` for every fine descendant.
The constant has the same uniform parameter scope as A1x. -/
def OneDimCitedSpatialA2xInternal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (CrCFL : {c : ℝ // 0 < c}) (Λ2 : ℝ) : Prop :=
  0 < Λ2 ∧
  ∀ (domain : SpatialInterval) (roots : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Cgrad : {c : ℝ // 1 ≤ c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (_href : Q.val.Reachable k U.val)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (M : Finset Q.val.PrismTag)
    (e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k),
    e.val.val =
      (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀).val.val -
        (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀).val.val →
    Q.val.StrictSpatialDescendantsOnPatchInternal U.val M →
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    oneDimRadauSpatialDescendantPatchInternal Q.val U.val p k
      (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀) load M -
      Real.sqrt (1/2 : ℝ) *
        Real.sqrt (∑ q ∈ M, oneDimRadauPrismTagSqInternal Q.val p k
          (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀) load q) ≤
      Λ2 * Real.sqrt (heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩
        domain.openDomain tEnd
        (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e))

end SpaceTimeOptimality.Optimality

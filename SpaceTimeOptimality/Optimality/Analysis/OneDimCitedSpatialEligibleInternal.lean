module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialBoundsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimUniformCitedEstimatesInternal

/-! Source-scoped applicability for the cited spatial A1x/A2x estimates.
The manuscript's positive constants are fixed before the projector bound,
admissibility constant, physical domain, data and run. Each application
requires projector stability on the actual old and new active/reduced meshes.
These propositions remain unasserted; they are not axioms. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The two numerical patch inequalities for one actual pair of selected
solutions. The second is applied only to a patch with genuine strict fine
and outgoing reduced spatial descendants. -/
def OneDimCitedSpatialAtInternal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Λ1 Λ2 : ℝ)
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k) : Prop :=
  letI : Fact (Bornology.IsBounded (domain.openDomain :
    Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let uQ := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀
  let uU := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀
  let E := heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩
    domain.openDomain tEnd
      (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e)
  ∀ M : Finset Q.val.PrismTag,
    oneDimRadauSpatialDescendantPatchInternal Q.val U.val p k uU load M -
      Real.sqrt (∑ q ∈ M, oneDimRadauPrismTagSqInternal Q.val p k uQ load q) ≤
        Λ1 * Real.sqrt E ∧
    (Q.val.StrictSpatialDescendantsOnPatchInternal U.val M →
      oneDimRadauSpatialDescendantPatchInternal Q.val U.val p k uU load M -
        Real.sqrt (1 / 2 : ℝ) *
          Real.sqrt (∑ q ∈ M, oneDimRadauPrismTagSqInternal Q.val p k uQ load q) ≤
            Λ2 * Real.sqrt E)

/-- Conservative actual source use of A1x/A2x. One common pair of positive
constants precedes every admissibility/projector constant and every run.
The data are the resolved initial finite-element H₀¹ value and the source
initial-slab H¹ load. The projector assumptions cover exactly the active
and outgoing reduced spatial meshes used on both levels. -/
def OneDimCitedSpatialEligibleEstimatesInternal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (CrCFL : {c : ℝ // 0 < c}) (Λ1 Λ2 : ℝ) : Prop :=
  0 < Λ1 ∧ 0 < Λ2 ∧
  ∀ (Cstb : {c : ℝ // 0 < c})
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Cgrad : {c : ℝ // 1 ≤ c})
    (P : OneDimSpaceTimeMesh domain roots tEnd)
    (hP : P.IsAdmissible Cgrad CrCFL)
    (Q U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (_href : Q.val.Reachable k U.val),
    OneDimUniformCitedUsedProjectorsInternal p Cstb Q.val →
    OneDimUniformCitedUsedProjectorsInternal p Cstb U.val →
    ∀ (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain),
      u₀ ∈ oneDimConformingFESpace domain roots p
        (P.spatial ⟨0,P.time.slabCount_pos⟩) →
      ∀ (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
        2 (volume.restrict (Ioo 0 tEnd.val))),
        OneDimModelLoadHasInitialH1Internal domain roots tEnd P load →
        ∀ (e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k),
          e.val.val =
            (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀.value.val).val.val -
              (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀.value.val).val.val →
          OneDimCitedSpatialAtInternal p k Λ1 Λ2 domain roots tEnd Cgrad CrCFL
            P hP Q U load u₀.value.val e

end SpaceTimeOptimality.Optimality

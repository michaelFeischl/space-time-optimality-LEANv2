module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialMarkedOutputInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialEligibleInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialPatchPartitionInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialScalarInternal

/-! Conditional spatial mass reduction from the exact cited A1x/A2x
patch inequalities and the proved physical parent partition. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Both source spatial estimates together give a uniform squared mass
bound for any legal marked output. The cited propositions are explicit,
unasserted inputs; all physical patch accounting is proved here. -/
theorem oneDimCitedSpatial_markedOutput_mass_of_at_internal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (CrCFL : {c : ℝ // 0 < c}) (Λ1 Λ2 : ℝ)
    (hΛ1 : 0 < Λ1) (hΛ2 : 0 < Λ2)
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
        (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀).val.val)
    (hAt : OneDimCitedSpatialAtInternal p k Λ1 Λ2 domain roots tEnd
      Cgrad CrCFL P hP Q U load u₀ e)
    (δ : ℝ) (hδ : 0 < δ) :
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    (∑ q : U.val.PrismTag, oneDimRadauPrismTagSqInternal U.val p k
      (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀) load q) ≤
      (1 + δ) *
        ((∑ q ∈ Mxᶜ, oneDimRadauPrismTagSqInternal Q.val p k
          (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀) load q) +
         (1 / 2 : ℝ) * (∑ q ∈ Mx, oneDimRadauPrismTagSqInternal Q.val p k
          (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀) load q)) +
      (1 + 1 / δ) * (Λ1 ^ 2 + Λ2 ^ 2) *
        heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd
          (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let sol := fun A => oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP A load u₀
  let xM := oneDimRadauSpatialDescendantPatchInternal Q.val U.val p k (sol U) load Mx
  let xC := oneDimRadauSpatialDescendantPatchInternal Q.val U.val p k (sol U) load Mxᶜ
  let yM := Real.sqrt (∑ q ∈ Mx, oneDimRadauPrismTagSqInternal Q.val p k (sol Q) load q)
  let yC := Real.sqrt (∑ q ∈ Mxᶜ, oneDimRadauPrismTagSqInternal Q.val p k (sol Q) load q)
  let E := heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd
      (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e)
  have hE : 0 ≤ E := heatAmbientXSourceEnergyInternal_nonneg _ _ _ _
  have h1 := (hAt Mxᶜ).1
  have hstrict := Q.val.nestedOutput_strictSpatialDescendants_internal
    U.val k Cgrad CrCFL Q.property.2 Mt Mx hOut
  have h2 := (hAt Mx).2 hstrict
  change xC - yC ≤ Λ1 * Real.sqrt E at h1
  change xM - Real.sqrt (1 / 2 : ℝ) * yM ≤ Λ2 * Real.sqrt E at h2
  have h1' : xC ≤ yC + Λ1 * Real.sqrt E := by linarith only [h1]
  have h2' : xM ≤ Real.sqrt (1 / 2 : ℝ) * yM + Λ2 * Real.sqrt E := by linarith only [h2]
  have hpair := oneDimCitedSpatial_twoPatch_young_internal
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (mul_nonneg hΛ1.le (Real.sqrt_nonneg _))
    (mul_nonneg hΛ2.le (Real.sqrt_nonneg _)) hδ h1' h2'
  have hsqM : yM ^ 2 = ∑ q ∈ Mx, oneDimRadauPrismTagSqInternal Q.val p k (sol Q) load q :=
    Real.sq_sqrt (Finset.sum_nonneg fun q _ => NNReal.coe_nonneg _)
  have hsqC : yC ^ 2 = ∑ q ∈ Mxᶜ, oneDimRadauPrismTagSqInternal Q.val p k (sol Q) load q :=
    Real.sq_sqrt (Finset.sum_nonneg fun q _ => NNReal.coe_nonneg _)
  have herr : (Λ1 * Real.sqrt E) ^ 2 + (Λ2 * Real.sqrt E) ^ 2 =
      (Λ1 ^ 2 + Λ2 ^ 2) * E := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hE]
    ring
  change xC ^ 2 + xM ^ 2 ≤ _ at hpair
  rw [hsqC, hsqM, herr] at hpair
  have hpart := oneDimCitedSpatial_patch_partition_internal Q.val U.val p k href (sol U) load Mx
  change (∑ q : U.val.PrismTag, oneDimRadauPrismTagSqInternal U.val p k (sol U) load q) = xM ^ 2 + xC ^ 2 at hpart
  calc
    _ = xM ^ 2 + xC ^ 2 := hpart
    _ = xC ^ 2 + xM ^ 2 := add_comm _ _
    _ ≤ _ := by simpa only [mul_assoc] using hpair

end SpaceTimeOptimality.Optimality

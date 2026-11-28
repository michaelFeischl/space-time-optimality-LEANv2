module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialEligibleRegularEstimatesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFiniteProjectorStabilityInternal

/-! The companion's two spatial constants precede projector eligibility.
A finite-pair projector bound therefore supplies all spatial use sites. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The source-eligible spatial inequalities give the regular-load family
with the original uniform spatial coefficients. Each pair is supplied with
its own finite full-H and V projector bound after those coefficients. -/
theorem planeNVBCitedSpatialRegular_of_finiteEligibility_internal
    (Ω : Opens NVBPlane) (r : ℕ) (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n}) (Cr : {c : ℝ // 0 < c})
    (eligible : PlaneNVBCitedSpatialEligibleRegularEstimatesInternal Ω r a j p Cr) :
    PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a j p Cr := by
  let : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a.property.1.2.1⟩
  obtain ⟨Λ1, Λ2, hΛ1, hΛ2, bounds⟩ := eligible
  refine ⟨Λ1, Λ2, hΛ1, hΛ2, ?_⟩
  intro T Cg P hP Q x hx f hf
  obtain ⟨C, hPsites, hQsites⟩ := planeNVB_exists_pairUsedMassProjectorStability_internal P Q.val p
  exact bounds C Cg P hP Q hPsites hQsites x hx f hf

end SpaceTimeOptimality.Optimality

module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAugmentedOfSpatialApproximation
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedSpatialProof
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBShapeBound

/-! The inf-sup coefficient of the Radau companion paper, Theorem 3.5, for all planar
forests with the same upper bound on the squared diameter divided by area. -/

public section
open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- One augmented coefficient works across domains, refinement forests,
horizons and meshes with the stated shape, CFL, grading and projector bounds. -/
theorem planeNVB_shape_uniform_augmented_infSup
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ) (σ : {s : ℝ // 1 ≤ s})
    (Cs : {c : ℝ // 0 < c}) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c}) :
    ∃ γ : {c : ℝ // 0 < c}, ∀ {Ω : Opens NVBPlane} {r : ℕ}
      {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ.val → ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
      Q.IsAdmissibleInternal Cg Cr → Q.UsesMassProjectorStabilityInternal p Cs →
      PlaneNVBAugmentedRadauInfSupInternal Q p ⟨j+2,Nat.le_add_left 2 j⟩ γ.val := by
  obtain ⟨C,hC,marked⟩ := exists_planar_marked_spatial_interpolation p σ.val
    (zero_lt_one.trans_le σ.property)
  obtain ⟨γ,bound⟩ := planeNVB_uniform_augmented_of_firstOrderBound p j Cs Cg Cr hC
  refine ⟨γ,?_⟩
  intro Ω r a hb shape T Q adm sites
  refine bound (a:=a) ?_ Q adm sites
  intro M H hH diam z
  obtain ⟨J,estimate,_⟩ := marked M (fun n => shape (M.val.leafNodes.get n)) ∅
  refine ⟨J z,?_⟩
  let f := z.value.val-(J z).val.value.val
  have weighted : Real.sqrt (M.localInvDiameterMassSqInternal f) ≤ C*‖z‖ := by
    rw [← M.fullInvDiameterMassNorm_eq_internal]
    exact (le_add_of_nonneg_right (norm_nonneg (J z))).trans (estimate z)
  exact (M.localMass_le_diameter_weighted_internal H hH diam f).trans
    ((mul_le_mul_of_nonneg_left weighted hH).trans_eq (by ring))

end SpaceTimeOptimality.Optimality

module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal

/-! Equivalence of the two actual physical mass norms on one finite
planar triangulation, with a coefficient that may depend on that mesh. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

/-- On an individual physical mesh the source's diameter-weighted mass
norm and the usual L² norm bound each other, with one positive coefficient. -/
theorem PlaneNVBMeshV2.exists_finiteDiameterMassEquivalence_internal
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
    ∃ C : {c : ℝ // 0 < c}, ∀ h : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω,
      M.fullInvDiameterMassNormInternal h ≤ C.val * ‖h‖ ∧
      ‖h‖ ≤ C.val * M.fullInvDiameterMassNormInternal h := by
  let d := fun i : Fin M.val.leafNodes.length =>
    Metric.diam (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior
  have hd i : 0 ≤ d i := (M.cellDiameter_pos_internal i).le
  let C := (∑ i, (d i + (d i)⁻¹)) + 1
  have hs : 0 ≤ ∑ i, (d i + (d i)⁻¹) :=
    Finset.sum_nonneg fun i _ => add_nonneg (hd i) (inv_nonneg.mpr (hd i))
  have hC : 0 < C := by dsimp only [C]; linarith only [hs]
  have bounds (i) : d i ≤ C ∧ (d i)⁻¹ ≤ C := by
    have hr := Finset.single_le_sum (s := Finset.univ) (f := fun j => d j + (d j)⁻¹)
      (fun j _ => add_nonneg (hd j) (inv_nonneg.mpr (hd j))) (Finset.mem_univ i)
    dsimp only [C]
    constructor <;> linarith only [hr, hd i, inv_nonneg.mpr (hd i)]
  refine ⟨⟨C, hC⟩, ?_⟩
  intro h
  constructor
  · have sqBound :
        (∑ l : Fin M.val.leafNodes.length, (d l)⁻¹^2 *
          ‖M.cellL2RestrictionInternal (M.val.leafNodes.get l) (List.get_mem _ l) h‖^2)
          ≤ C^2 * ‖h‖^2 := by
      rw [← M.localMassPartition_internal h, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr (hd l)) (bounds l).2 2) (sq_nonneg _)
    exact (Real.sqrt_le_sqrt sqBound).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC.le, Real.sqrt_sq (norm_nonneg _)])
  · rw [M.fullInvDiameterMassNorm_eq_internal]
    exact M.localMass_le_diameter_weighted_internal C hC.le (fun i => (bounds i).1) h

end SpaceTimeOptimality.Optimality

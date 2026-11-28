module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBShapeBound
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal

/-! Comparing the physical mesh weights with a prescribed shape bound. -/

public section
open Set Metric MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.invAreaMassNorm_le_of_shapeBound {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (σ : {s : ℝ // 1 ≤ s})
    (shape : a.HasShapeBound σ.val) (w : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
    M.fullInvAreaMassNormInternal w ≤ Real.sqrt σ.val * M.fullInvDiameterMassNormInternal w := by
  unfold PlaneNVBMeshV2.fullInvAreaMassNormInternal PlaneNVBMeshV2.fullInvDiameterMassNormInternal
  rw [← Real.sqrt_mul (zero_le_one.trans σ.property)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let n := M.val.leafNodes.get i
  let A := volume.real (a.nodeTriangle n).triangle.closedInterior
  let d := diam (a.nodeTriangle n).triangle.closedInterior
  have hA : 0 < A := (a.nodeTriangle n).area_pos_internal
  have hd : 0 < d := M.cellDiameter_pos_internal i
  have h : (1:ℝ)/A ≤ σ.val / d^2 :=
    (div_le_div_iff₀ hA (sq_pos_of_pos hd)).mpr (by simpa only [one_mul] using shape n)
  have comp : A⁻¹ ≤ σ.val * d⁻¹^2 := by simpa only [one_div,div_eq_mul_inv,inv_pow,one_mul] using h
  exact (mul_le_mul_of_nonneg_right comp (sq_nonneg _)).trans_eq (mul_assoc ..)

end SpaceTimeOptimality.Optimality

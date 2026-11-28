module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The diameter-weighted spatial projector estimate in the Radau companion paper:511–515. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "H" => SpatialL2 (Subtype.mk 2 (Nat.zero_lt_succ 1)) Ω

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- The weighted restriction to the product of all physical cell L² spaces. -/
noncomputable def PlaneNVBMeshV2.invDiameterRestrictions
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
    H →ₗ[ℝ] PiLp 2 (fun l : Fin M.val.leafNodes.length =>
      Lp ℝ 2 (volume.restrict (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior)) where
  toFun h := WithLp.toLp 2 fun l =>
    (Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior)⁻¹ •
    M.cellL2RestrictionInternal _ (List.get_mem _ l) h
  map_add' u v := by ext1 l; exact (congrArg (_ • ·) (map_add _ u v)).trans (smul_add ..)
  map_smul' c u := by ext1 l; exact (congrArg (_ • ·) (map_smul _ c u)).trans (smul_comm ..)

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
theorem PlaneNVBMeshV2.norm_invDiameterRestrictions
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (h : H) :
    ‖M.invDiameterRestrictions h‖ = M.fullInvDiameterMassNormInternal h := by
  rw [← Real.sqrt_sq (norm_nonneg (M.invDiameterRestrictions h)),PiLp.norm_sq_eq_of_L2]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro l _
  change ‖(Metric.diam _)⁻¹ • M.cellL2RestrictionInternal _ (List.get_mem _ l) h‖^2 = _
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr Metric.diam_nonneg),mul_pow]

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- The inverse-diameter mass expression satisfies the difference triangle inequality. -/
theorem PlaneNVBMeshV2.fullInvDiameterMassNorm_sub_le
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (u v : H) :
    M.fullInvDiameterMassNormInternal (u-v) ≤
      M.fullInvDiameterMassNormInternal u + M.fullInvDiameterMassNormInternal v := by
  rw [← M.norm_invDiameterRestrictions,← M.norm_invDiameterRestrictions,← M.norm_invDiameterRestrictions,map_sub]
  exact norm_sub_le _ _

/-- On every projector-stable mesh, comparison with any conforming spatial
field gives the quasi-best weighted mass bound. The factor is independent of
the comparison field, the mesh size, and the data. -/
theorem PlaneNVBMeshV2.fullMassProjector_weighted_approximation
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1 ≤ q})
    (Cs : {c : ℝ // 0 < c}) (stable : M.FullMassProjectorStabilityAtInternal p Cs)
    (h : H) (w : planeNVBConformingFESubmoduleInternal p M) :
    M.fullInvDiameterMassNormInternal (h-(M.fullMassProjectorInternal p h).val.value.val) ≤
      (1+Cs.val)*M.fullInvDiameterMassNormInternal (h-w.val.value.val) := by
  let P := M.fullMassProjectorInternal p
  let V := (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp
    (planeNVBConformingFESubmoduleInternal p M).subtypeL
  have fixed : P (V w) = w :=
    (M.fullMassProjector_existsUnique_internal p (V w)).unique
      (M.fullMassProjector_pair_internal p (V w)) (fun _ => rfl)
  have diff : h-V (P h) = (h-V w) - V (P (h-V w)) := by
    rw [map_sub,fixed,map_sub]
    abel
  change M.fullInvDiameterMassNormInternal (h-V (P h)) ≤ (1+Cs.val)*M.fullInvDiameterMassNormInternal (h-V w)
  rw [diff]
  rw [add_mul,one_mul]
  exact (M.fullInvDiameterMassNorm_sub_le _ _).trans (add_le_add le_rfl (stable.1 (h-V w)))

end SpaceTimeOptimality.Optimality

module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullInvDiameterMassNorm
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalMassPartitionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellDisjointResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2RestrictionInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal

/-! Monotonicity of the inverse-diameter L² weight on nested physical triangles. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "H" => SpatialL2 (Subtype.mk 2 (Nat.zero_lt_succ 1)) Ω

/-- The full L² mass on each physical parent is the sum over precisely its children. -/
theorem cellMass_eq_sum_fiber (M N : Mesh)
    (owner : Fin N.val.leafNodes.length → Fin M.val.leafNodes.length)
    (inside : ∀ n,(a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
      (a.nodeTriangle (M.val.leafNodes.get (owner n))).triangle.closedInterior)
    (v : H) (m : Fin M.val.leafNodes.length) :
    ‖M.cellL2RestrictionInternal _ (List.get_mem _ m) v‖^2 =
      ∑ n ∈ Finset.univ.filter (fun n => owner n=m), ‖N.cellL2RestrictionInternal _ (List.get_mem _ n) v‖^2 := by
  classical
  let mass (U : Mesh) (n : Fin U.val.leafNodes.length) :=
    ‖U.cellL2RestrictionInternal _ (List.get_mem _ n) v‖^2
  let child m := Finset.univ.filter fun n => owner n=m
  have le (m : Fin M.val.leafNodes.length) : ∑ n ∈ child m,mass N n ≤ mass M m := by
    let e : child m ↪ Fin N.val.leafNodes.length := ⟨Subtype.val,Subtype.val_injective⟩
    let C := a.nodeTriangle (M.val.leafNodes.get m)
    let g := M.cellL2RestrictionInternal _ (List.get_mem _ m) v
    have sub (z : child m) : (a.nodeTriangle (N.val.leafNodes.get (e z))).triangle.closedInterior ⊆ C.triangle.closedInterior := by
      have h := inside z.val
      rw [(Finset.mem_filter.mp z.property).2] at h
      exact h
    have bound := N.searchCell_subregion_energy_le_internal e C sub g
    have eq (z : child m) : planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (sub z)) ℝ g =
        N.cellL2RestrictionInternal _ (List.get_mem _ z.val) v := by
      apply Lp.ext
      exact (planeNVBSearchCellRestrictLp_ae_internal _ g).trans
        (((M.cellL2Restriction_ae_internal _ (List.get_mem _ m) v).filter_mono
          (ae_mono (Measure.restrict_mono_set volume (sub z)))).trans
            (N.cellL2Restriction_ae_internal _ (List.get_mem _ z.val) v).symm)
    simp only [eq] at bound
    exact (Finset.sum_coe_sort (child m) (mass N)).symm.le.trans bound
  have total : (∑ m,∑ n ∈ child m,mass N n) = ∑ m,mass M m := by
    rw [show (∑ m,∑ n ∈ child m,mass N n) = ∑ n, mass N n from Finset.sum_fiberwise Finset.univ owner _]
    exact (N.localMassPartition_internal v).trans (M.localMassPartition_internal v).symm
  exact (((Finset.sum_eq_sum_iff_of_le (fun m _ => le m)).1 total) m (Finset.mem_univ _)).symm

/-- Coarsening the weight decreases the inverse-diameter mass norm for every L² datum. -/
theorem fullInvDiameterMassNorm_le_of_refinement (M N : Mesh)
    (owner : Fin N.val.leafNodes.length → Fin M.val.leafNodes.length)
    (inside : ∀ n,(a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
      (a.nodeTriangle (M.val.leafNodes.get (owner n))).triangle.closedInterior)
    (v : H) : M.fullInvDiameterMassNormInternal v ≤ N.fullInvDiameterMassNormInternal v := by
  classical
  let K (U : Mesh) (l : Fin U.val.leafNodes.length) := (a.nodeTriangle (U.val.leafNodes.get l)).triangle.closedInterior
  let d (U : Mesh) (l : Fin U.val.leafNodes.length) := Metric.diam (K U l)
  let mass (U : Mesh) (l : Fin U.val.leafNodes.length) := ‖U.cellL2RestrictionInternal _ (List.get_mem _ l) v‖^2
  have pos (U : Mesh) (n : Fin U.val.leafNodes.length) : 0<d U n := by
    let B := a.nodeTriangle (U.val.leafNodes.get n)
    have h := B.area_le_diam_sq_internal
    have hn : 0≤d U n := Metric.diam_nonneg
    change _ ≤ (d U n)^2/2 at h
    by_contra! hz
    rw [le_antisymm hz hn] at h
    linarith [B.area_pos_internal]
  have order n : (d M (owner n))⁻¹ ≤ (d N n)⁻¹ := by
    apply (inv_le_inv₀ (pos _ _) (pos _ _)).2
    exact Metric.diam_mono (inside n) (a.nodeTriangle _).triangle.isCompact_closedInterior.isBounded
  apply Real.sqrt_le_sqrt
  change (∑ m,(d M m)⁻¹^2*mass M m) ≤ ∑ n,(d N n)⁻¹^2*mass N n
  calc
    _ = ∑ m,∑ n ∈ Finset.univ.filter (fun n => owner n=m),(d M (owner n))⁻¹^2*mass N n := by
      apply Finset.sum_congr rfl
      intro m _
      rw [show mass M m=_ from M.cellMass_eq_sum_fiber N owner inside v m,Finset.mul_sum]
      exact Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
    _ = _ := Finset.sum_fiberwise Finset.univ owner _
    _ ≤ ∑ n,(d N n)⁻¹^2*mass N n := Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (pos _ _).le) (order n) 2) (sq_nonneg _)

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

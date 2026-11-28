module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalMassPartitionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalApproximationInternal

/-! The physical diameter-weighted Scott–Zhang bound from the cited
companion gives first-order global mass approximation on every actual core. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

noncomputable def PlaneNVBMeshV2.localInvDiameterMassSqInternal (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (f : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) : ℝ :=
  ∑ l : Fin M.val.leafNodes.length,
    let n := M.val.leafNodes.get l
    (‖M.cellL2RestrictionInternal n (List.get_mem _ l) f‖/Metric.diam (a.nodeTriangle n).triangle.closedInterior)^2

/-- The fixed-forest, zero-Dirichlet spatial quasi-interpolant of the cited
companion equation spatial_J, with the weighted mass and energy terms. -/
def PlaneNVBLocalScottZhangFamilyInternal (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (p : {q : ℕ // 1≤q}) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
    ∃ J : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω →L[ℝ] planeNVBConformingFESubmoduleInternal p M,
    ∀ z,Real.sqrt (M.localInvDiameterMassSqInternal
      (z.value.val-(J z).val.value.val))+‖J z‖≤C*‖z‖

theorem PlaneNVBMeshV2.localMass_le_diameter_weighted_internal (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (H : ℝ) (hH : 0≤H)
    (hdiam : ∀ l : Fin M.val.leafNodes.length,Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior≤H)
    (f : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
    ‖f‖≤H*Real.sqrt (M.localInvDiameterMassSqInternal f) := by
  let n := fun l => M.val.leafNodes.get l
  let d := fun l => Metric.diam (a.nodeTriangle (n l)).triangle.closedInterior
  let v := fun l => ‖M.cellL2RestrictionInternal (n l) (List.get_mem _ l) f‖
  have hpos (l) : 0<d l := by
    have h := (a.nodeTriangle (n l)).area_le_diam_sq_internal
    have hp := (a.nodeTriangle (n l)).area_pos_internal
    have hn : 0≤d l := Metric.diam_nonneg
    change _≤(d l)^2/2 at h
    by_contra! hzero
    rw [le_antisymm hzero hn] at h
    linarith
  have hsq : ∑ l,(v l)^2≤H^2*∑ l,(v l/d l)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    have hv : 0≤v l/d l := div_nonneg (norm_nonneg _) (hpos l).le
    calc
      _ = ((v l/d l)*d l)^2 := congrArg (·^2) (div_mul_cancel₀ (v l) (hpos l).ne').symm
      _ ≤ ((v l/d l)*H)^2 := pow_le_pow_left₀ (mul_nonneg hv (hpos l).le)
        (mul_le_mul_of_nonneg_left (hdiam l) hv) 2
      _ = _ := by ring
  have he : (∑ l,(v l)^2)=‖f‖^2 := M.localMassPartition_internal f
  have hnon : 0≤M.localInvDiameterMassSqInternal f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hH (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hnon,← he]
  exact hsq

theorem planeNVBLocalScottZhang_firstOrder_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q})
    (h : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ C : ℝ,0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (H : ℝ),0≤H →
      (∀ l : Fin M.val.leafNodes.length,Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior≤H) →
      ∀ z : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω,∃ v : planeNVBConformingFESubmoduleInternal p M,
        ‖z.value.val-v.val.value.val‖≤C*H*‖z‖ := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro M H hH hd z
  obtain ⟨J,hJ⟩ := h M
  refine ⟨J z,?_⟩
  let f := z.value.val-(J z).val.value.val
  have hweight : Real.sqrt (M.localInvDiameterMassSqInternal f)≤C*‖z‖ :=
    (le_add_of_nonneg_right (norm_nonneg (J z))).trans (hJ z)
  exact (M.localMass_le_diameter_weighted_internal H hH hd f).trans
    ((mul_le_mul_of_nonneg_left hweight hH).trans_eq (by ring))

end SpaceTimeOptimality.Optimality

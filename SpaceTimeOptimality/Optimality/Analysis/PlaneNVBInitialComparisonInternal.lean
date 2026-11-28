module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeRefinementInternal
public import Mathlib.Data.ENNReal.Inv

/-! The initial and small-budget cases of the planar instance comparison.
The admissible competitors are the complete physical refinement class. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

theorem PlaneNVBInitialV2.rootCount_pos_internal (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) : 0<r := by
  by_contra! hr
  obtain rfl : r=0 := Nat.eq_zero_of_le_zero hr
  have nonempty := a.property.1.2.2.1.nonempty
  have hΩ : (Ω:Set NVBPlane)=∅ := by simpa only [iUnion_of_empty,interior_empty] using a.property.2.1
  exact nonempty.ne_empty hΩ

theorem PlaneNVBSpaceTimeMeshV2.prismCount_pos_internal (P : Mesh) : 0<P.prismCount := by
  let i : Fin P.time.slabCount := ⟨0,P.time.slabCount_pos⟩
  have hr := a.rootCount_pos_internal
  have hc := (P.spatial i).physical_cells_card_eq_roots_add_splits
  unfold prismCount
  rw [← Fin.sum_univ_def]
  exact (show 0<(P.spatial i).val.cells.toFinset.card by omega).trans_le (Finset.single_le_sum
    (f:=fun j => (P.spatial j).val.cells.toFinset.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- A count smaller than C times the initial count has no affordable
competitor, independently of the data and admissible refinement history. -/
theorem PlaneNVBSpaceTimeMeshV2.comparison_empty_of_small_budget_internal (P : Mesh)
    (k : {q : ℕ // 2≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (C : ℝ) (hC : 0≤C) (N : ℕ) (hN : (N:ℝ)<C*P.prismCount) :
    {q : ComparisonMeshInternal k Cg Cr P | C*(q.val.prismCount:ℝ)≤N}=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  have bound : (P.prismCount:ℝ)≤q.val.prismCount := by exact_mod_cast prismCount_le_of_reachable_internal q.property.1
  exact (not_le_of_gt (hN.trans_le (mul_le_mul_of_nonneg_left bound hC))) hq

/-- The manuscript uses the extended infimum. At the initial level this
is +∞ for every C>1, for any data-dependent estimator on actual meshes. -/
theorem PlaneNVBSpaceTimeMeshV2.initial_comparison_inf_internal (P : Mesh)
    (k : {q : ℕ // 2≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (C : ℝ) (hC : 1<C)
    (η : ComparisonMeshInternal k Cg Cr P → ENNReal) :
    sInf (η '' {q : ComparisonMeshInternal k Cg Cr P | C*(q.val.prismCount:ℝ)≤P.prismCount})=⊤ := by
  have hp : 0<(P.prismCount:ℝ) := by exact_mod_cast P.prismCount_pos_internal
  have h := P.comparison_empty_of_small_budget_internal k Cg Cr C (zero_le_one.trans hC.le) P.prismCount
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hC hp)
  rw [h,image_empty,sInf_empty]

end SpaceTimeOptimality.Optimality

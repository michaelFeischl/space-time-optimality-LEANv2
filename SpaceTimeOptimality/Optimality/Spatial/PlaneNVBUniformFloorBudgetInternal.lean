module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestSizeEnergyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAllConformingTargetsReachableV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinesFullGeneration
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayRawHistoryV2Internal

/-! Existence of a uniform initial generation and linear cost of the
actual first qualifying planar generation, compared with any similarly
sized physical triangulation in the same forest. -/

public section

open Set Metric

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

private theorem fullTree_eq_binary (g : ℕ) : PlaneNVBUniformTree.fullTree g=oneDimFullGenerationTree g := by
  induction g with
  | zero => rfl
  | succ n ih => rw [PlaneNVBUniformTree.fullTree_succ_eq_node,oneDimFullGenerationTree,ih]

theorem PlaneNVBMeshV2.fixedPatchReachable_fullGeneration_of_height_internal
    (M : PlaneNVBMeshV2 Ω r a) (g : ℕ) (h : ∀ i,(M.val.refinement i).height≤g) :
    Relation.ReflTransGen FixedPatchStep M (fullGeneration a g) := by
  apply (fixedPatchReachable_iff_history_internal _ _).mpr
  intro z hz
  change PlaneNVBTree.isInternalAt (PlaneNVBUniformTree.fullTree g) z.path
  rw [fullTree_eq_binary,PlaneNVBTree.isInternalAt_iff_mem_internalPaths]
  exact (OneDimTreeRefines.iff_internalPaths_subset _ _).mp
    (OneDimTreeRefines.to_fullGeneration_of_height_le _ _ (h z.root))
    ((PlaneNVBTree.isInternalAt_iff_mem_internalPaths _ _).mp hz)

/-- A single conforming uniform mesh refines the active meshes of all
initial slabs by finite allowed planar patch refinements. -/
theorem PlaneNVBInitialV2.exists_commonUniformGeneration_internal {ι : Type*} [Fintype ι]
    (a : PlaneNVBInitialV2 Ω r) (M : ι → PlaneNVBMeshV2 Ω r a) :
    ∃ g : ℕ,∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (M i) (PlaneNVBMeshV2.fullGeneration a g) := by
  let g := ∑ i,∑ j,((M i).val.refinement j).height
  refine ⟨g,fun i => (M i).fixedPatchReachable_fullGeneration_of_height_internal g ?_⟩
  intro j
  exact (Finset.single_le_sum (fun b _ => Nat.zero_le (((M i).val.refinement b).height)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun i => ∑ b,((M i).val.refinement b).height) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- The least uniform diameter floor has physical triangle count at most
the base cost or a linear multiple of the competitor count. Its spatial
threshold is d, and the competitor's squared diameters are at most L d. -/
theorem PlaneNVBInitialV2.uniformFloor_card_le_internal (a : PlaneNVBInitialV2 Ω r) (gStar : ℕ)
    (d : {x : ℝ // 0<x}) (L : ℝ) (M : PlaneNVBMeshV2 Ω r a)
    (hM : ∀ c∈M.val.cells,diam c^2≤L*d.val) :
    let n := a.uniformFloorOffsetInternal gStar d
    (((PlaneNVBMeshV2.fullGeneration a (gStar+n)).val.cells.toFinset.card:ℕ):ℝ) ≤
      max ((r:ℝ)*2^gStar) (16*(r:ℝ)*L*M.val.cells.toFinset.card) := by
  intro n
  rw [PlaneNVBMeshV2.fullGeneration_card_internal,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  cases hn : n with
  | zero => simpa only [Nat.add_zero] using le_max_left ((r:ℝ)*2^gStar) (16*(r:ℝ)*L*M.val.cells.toFinset.card)
  | succ m =>
    have prev := (a.uniformFloorOffset_spec_internal gStar d).2 m (show m<n by omega)
    unfold PlaneNVBInitialV2.uniformFloorQualifiesInternal at prev
    push_neg at prev
    obtain ⟨c,hc,large⟩ := prev
    have diam := a.uniform_triangle_diam_le_internal (gStar+m) c hc
    have pos : 0<(2:ℝ)^(gStar+m) := by positivity
    have cost := M.root_energy_le_card_internal (L*d.val) hM
    have bound := (lt_div_iff₀ pos).mp (large.trans_le diam)
    have step : (2:ℝ)^(gStar+(m+1))≤16*L*M.val.cells.toFinset.card := by
      apply (mul_le_mul_iff_right₀ d.property).mp
      rw [← Nat.add_assoc,pow_succ]
      nlinarith only [bound,cost]
    exact (mul_le_mul_of_nonneg_left step (Nat.cast_nonneg r)).trans ((show (r:ℝ)*(16*L*M.val.cells.toFinset.card)=
      16*(r:ℝ)*L*M.val.cells.toFinset.card by ring).le.trans (le_max_right _ _))

end SpaceTimeOptimality.Optimality

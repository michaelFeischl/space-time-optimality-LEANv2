module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimFiniteSearchCapInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPricedStoppingErrorInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalSearchWeightRefinementInternal

/-! Error and finite cost of every stopping outcome with the actual spatial
projection errors of the fine Radau trial and the original data. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (F : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
local notation "Mesh" => OneDimForestMesh domain roots

/-- The cost bound precedes the data, price, time node, and every tie choice.
The error is the exact finite physical leaf sum used in the temporal tiling
price. The uniform full-generation envelope used here may be larger than a
size-optimal comparator. -/
theorem oneDimPhysicalPricedSearch_eventualCostError_internal (N : Mesh) (hg : N.IsTwoToOneGraded) :
    ∃ B₀ : ℕ, ∀ B≥B₀, ∀ (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k)
      (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
      (I : ℝ × ℝ) (β : NNReal) (out),
      let e := oneDimPhysicalSearchWeightInternal F p k u f
      let w := oneDimFiniteSearchWeightInternal F I e
      N.PricedRunInternal w β B (fun _ => 0) out →
      ∃ (M : Mesh) (v : SpatialInterval → NNReal), out=some (M,v) ∧ M.cells.length≤B₀ ∧
        oneDimFiniteSearchLeafSumInternal F I e M+β*(M.cells.length : NNReal)≤3*β*B₀ := by
  obtain ⟨B₀,hcap⟩ := oneDimFiniteSearch_eventualBoundedResult_internal F N hg
  refine ⟨B₀,?_⟩
  intro B hB u f I β out e w hrun
  obtain ⟨M,v,rfl,hM⟩ := hcap B hB I e β (fun _ => 0) out hrun
  refine ⟨M,v,rfl,hM,?_⟩
  have herr := hrun.stoppingError_le_internal (oneDimFinitePhysicalSearchWeight_midpoint_le_internal F p k u f I)
  change oneDimFiniteSearchLeafSumInternal F I e M≤2*β*(M.cells.length : NNReal) at herr
  have hcost : (M.cells.length : NNReal) ≤ B₀ := by exact_mod_cast hM
  calc
    _ ≤ 2*β*(M.cells.length : NNReal)+β*M.cells.length := add_le_add herr le_rfl
    _ = 3*β*(M.cells.length : NNReal) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost (by positivity)

end SpaceTimeOptimality.Optimality

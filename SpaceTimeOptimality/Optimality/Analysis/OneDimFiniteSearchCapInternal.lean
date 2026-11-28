module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPhysicalPricedSearchInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionPhysicalGradingInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinesFullGeneration
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFiniteSearchWeightInternal

/-! Eventual retention of all genuine interval search choices at a finite cap,
using an actual uniform forest which contains every possible positive mark. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {v : ℕ // 0<v}}
local notation "Mesh" => OneDimForestMesh domain roots

theorem OneDimForestMesh.PricedRunInternal.result_of_finite_target_internal
    {w ν : SpatialInterval → NNReal} {β : NNReal} {B : ℕ} {N : Mesh} {out}
    (h : PricedRunInternal w β B N ν out) (H : Mesh) (hH : H.IsTwoToOneGraded)
    (hzero : ∀ s∈H.cells, w s=0) (hB : H.cells.length≤B)
    (hg : N.IsTwoToOneGraded) (href : N.Refines H) :
    ∃ (M : Mesh) (v : SpatialInterval → NNReal), out=some (M,v) ∧ M.Refines H := by
  induction h with
  | discardInitial N ν hsmall =>
    exact (Nat.not_lt_of_ge ((cells_length_le_of_refines href).trans hB) hsmall).elim
  | retain => exact ⟨_,_,rfl,href⟩
  | discardCap N ν hcap hactive =>
    obtain ⟨m,hm⟩ := N.exists_pricedMarkInternal ν w β hactive
    have hn : m∉H.cells := fun hmem =>
      (N.pricedMark_weight_pos_internal ν w β m hm).ne' (hzero m hmem)
    obtain ⟨s,hs,_,_,hnecessary⟩ := N.exists_executable_necessary_singletonPatch_internal m hg hm.1
    have hcount := cells_length_le_of_refines (hnecessary H href hH hn)
    rw [N.split_singleton_cells_length_internal s hs,hcap] at hcount
    omega
  | step N ν m s out _ _ hm _ _ hgraded hnecessary _ ih =>
    have hn : m∉H.cells := fun hmem =>
      (N.pricedMark_weight_pos_internal ν w β m hm).ne' (hzero m hmem)
    exact ih hgraded (hnecessary H href hH hn)

private theorem no_internal_of_finer_leaf (A H : Mesh) (hAH : A.Refines H)
    (s : SpatialInterval) (hs : s∈H.cells) : s∉A.internalCells := by
  intro h
  obtain ⟨i,p,hp,rfl⟩ := (A.mem_internalCells_iff s).mp h
  have hmono := (OneDimTreeRefines.iff_internalPaths_subset _ _).mp ((A.refines_iff_structurallyRefines H).mp hAH i)
  exact H.not_internalCell_of_mem_cells _ hs ((H.mem_internalCells_iff _).mpr ⟨i,p,hmono hp,rfl⟩)

/-- One finite cap works for all prices, all weight data and every legal
marking tie, independently of the time node. It depends only on the starting
forest and the finite collection of fine spatial meshes. -/
theorem oneDimFiniteSearch_eventualBoundedResult_internal
    {T : {t : ℝ // 0<t}} (F : OneDimSpaceTimeMesh domain roots T) (N : Mesh) (hg : N.IsTwoToOneGraded) :
    ∃ B₀ : ℕ, ∀ B≥B₀, ∀ (I : ℝ × ℝ) (e : Fin F.time.slabCount → SpatialInterval → NNReal)
      (β : NNReal) (ν : SpatialInterval → NNReal) (out),
      N.PricedRunInternal (oneDimFiniteSearchWeightInternal F I e) β B ν out →
      ∃ (M : Mesh) (v : SpatialInterval → NNReal), out=some (M,v) ∧ M.cells.length≤B₀ := by
  let g := max (Finset.univ.sup fun i => (N.refinement i).height)
    (Finset.univ.sup fun j : Fin F.time.slabCount => Finset.univ.sup fun i => ((F.spatial j).refinement i).height)
  let H := oneDimUniformGenerationMesh domain roots g
  have hN : N.Refines H := N.refines_uniformGeneration_of_height_le _ (fun i =>
    (Finset.le_sup (f:=fun l => (N.refinement l).height) (Finset.mem_univ i)).trans (le_max_left ..))
  have hF (j : Fin F.time.slabCount) : (F.spatial j).Refines H := by
    apply (F.spatial j).refines_uniformGeneration_of_height_le
    intro i
    apply le_trans (Finset.le_sup (f:=fun l => ((F.spatial j).refinement l).height) (Finset.mem_univ i))
    exact (Finset.le_sup (f:=fun j : Fin F.time.slabCount => Finset.univ.sup fun i => ((F.spatial j).refinement i).height) (Finset.mem_univ j)).trans (le_max_right ..)
  refine ⟨H.cells.length,?_⟩
  intro B hB I e β ν out h
  have hz s (hs : s∈H.cells) := oneDimFiniteSearchWeight_eq_zero_of_not_internal F I e s
    (fun j _ => no_internal_of_finer_leaf _ H (hF j) s hs)
  obtain ⟨M,v,ho,hMH⟩ := h.result_of_finite_target_internal H (oneDimUniformGenerationMesh_isTwoToOneGraded domain roots g) hz hB hg hN
  exact ⟨M,v,ho,OneDimForestMesh.cells_length_le_of_refines hMH⟩

end SpaceTimeOptimality.Optimality

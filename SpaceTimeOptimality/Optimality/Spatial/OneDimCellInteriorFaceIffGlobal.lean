module
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestInteriorFaceCoordinates
public import SpaceTimeOptimality.Optimality.Spatial.OneDimInteriorFaceOwner
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestCellInteriorFaceCoordinates
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

public section
open Set
namespace SpaceTimeOptimality.Optimality

private theorem oneDimCellLeftOwnerExists
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (R : SpatialInterval)
    (hR : R ∈ M.cells) (x : ℝ) (hRleft : R.left = x)
    (hxleft : domain.left < x) :
    ∃ L ∈ M.cells, L.right = x := by
  classical
  let C : Set ℝ := ⋃ c ∈ M.cells.toFinset,
    if c.right ≤ x then Icc c.left c.right else ∅
  have hCclosed : IsClosed C := by
    apply isClosed_biUnion_finset
    intro c hc
    by_cases h : c.right ≤ x
    · simp only [if_pos h]
      exact isClosed_Icc
    · simp only [if_neg h]
      exact isClosed_empty
  have hsub : Ioo domain.left x ⊆ C := by
    intro y hy
    have hyDom : y ∈ Icc domain.left domain.right := by
      have hRinside := M.cell_inside R hR
      exact ⟨hy.1.le, by linarith [hRinside.2, R.left_lt_right, hRleft, hy.2]⟩
    obtain ⟨c, hc, hyc⟩ := (M.cells_cover_iff y).mp hyDom
    have hcle : c.right ≤ x := by
      by_contra h
      have hclt : x < c.right := lt_of_not_ge h
      have hxc : x ∈ Icc c.left c.right := ⟨by linarith [hyc.1, hy.2], hclt.le⟩
      have hxR : x ∈ Icc R.left R.right := by
        rw [← hRleft]
        exact ⟨le_rfl, R.left_lt_right.le⟩
      by_cases hcR : c = R
      · subst c
        linarith [hyc.1, hy.2, hRleft]
      · rcases M.cells_intersection_endpoint c R hc hR hcR x hxc hxR with h | h
        · linarith [h.1, hclt, hRleft]
        · linarith [h.2, R.left_lt_right, hRleft]
    change y ∈ ⋃ c ∈ M.cells.toFinset,
      if c.right ≤ x then Icc c.left c.right else ∅
    refine mem_biUnion (List.mem_toFinset.mpr hc) ?_
    simp [hcle, hyc]
  have hxclosure : x ∈ closure (Ioo domain.left x) := by
    rw [closure_Ioo (ne_of_lt hxleft)]
    exact ⟨hxleft.le, le_rfl⟩
  have hxC : x ∈ C := (closure_minimal hsub hCclosed) hxclosure
  change x ∈ ⋃ c ∈ M.cells.toFinset,
    if c.right ≤ x then Icc c.left c.right else ∅ at hxC
  simp only [Set.mem_iUnion] at hxC
  obtain ⟨L, hLfin, hLx⟩ := hxC
  have hL : L ∈ M.cells := List.mem_toFinset.mp hLfin
  by_cases hLle : L.right ≤ x
  · have hLx' : x ∈ Icc L.left L.right := by
      simpa only [if_pos hLle] using hLx
    exact ⟨L, hL, le_antisymm hLle hLx'.2⟩
  · simp only [if_neg hLle] at hLx
    simp at hLx

theorem oneDimCellInteriorFaceCoordinates_iff_global_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (M : OneDimForestMesh domain rootCount)
    (T : {c : SpatialInterval // c ∈ M.cells}) (x : ℝ) :
    x ∈ M.cellInteriorFaceCoordinates T ↔
      x ∈ M.interiorFaceCoordinates ∧
        (x = T.val.left ∨ x = T.val.right) := by
  classical
  constructor
  · intro hx
    have hx' : x ∈ ({T.val.left, T.val.right} : Finset ℝ).filter
        (fun y => domain.left < y ∧ y < domain.right) := hx
    obtain ⟨hend, hinside⟩ := Finset.mem_filter.mp hx'
    have hend' : x = T.val.left ∨ x = T.val.right := by
      simpa using hend
    constructor
    · change x ∈ (M.cells.toFinset.image SpatialInterval.right).filter
          (fun y => domain.left < y ∧ y < domain.right)
      apply Finset.mem_filter.mpr
      constructor
      · rcases hend' with hleft | hright
        · obtain ⟨L, hL, hLright⟩ := oneDimCellLeftOwnerExists M T.val T.property x hleft.symm hinside.1
          exact Finset.mem_image.mpr ⟨L, List.mem_toFinset.mpr hL, hLright⟩
        · exact Finset.mem_image.mpr ⟨T.val, List.mem_toFinset.mpr T.property, hright.symm⟩
      · exact hinside
    · exact hend'
  · rintro ⟨hxGlobal, hend⟩
    have hxInside : domain.left < x ∧ x < domain.right := by
      have hx' : x ∈ (M.cells.toFinset.image SpatialInterval.right).filter
          (fun y => domain.left < y ∧ y < domain.right) := hxGlobal
      exact (Finset.mem_filter.mp hx').2
    change x ∈ ({T.val.left, T.val.right} : Finset ℝ).filter
      (fun y => domain.left < y ∧ y < domain.right)
    apply Finset.mem_filter.mpr
    constructor
    · simpa using hend
    · exact hxInside

end SpaceTimeOptimality.Optimality

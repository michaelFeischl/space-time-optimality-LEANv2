module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedMidpointCellsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellContainment
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGeneration

/-! Physical half-size for cells of any mesh refining a marked midpoint
bisection, localized by a single point of interior intersection. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimForestMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}

/-- Any finer leaf meeting the interior of the marked region in positive
length lies in one of its two physical children and has at most half its size. -/
theorem exists_midpointChild_of_refines_marked_internal {P U : OneDimForestMesh domain roots}
    {T J : SpatialInterval} (hT : T ∈ P.cells) (href : (P.splitMarkedCellsInternal {T}).Refines U)
    (hJ : J ∈ U.cells) {x : ℝ} (hxJ : x ∈ Set.Ioo J.left J.right)
    (hxT : x ∈ Set.Ioo T.left T.right) :
    ∃ side : Bool, J.oneDimClosedCell ⊆ (T.midpointChild side).oneDimClosedCell ∧
      J.right-J.left ≤ (T.right-T.left)/2 := by
  classical
  obtain ⟨C,hC,hsub⟩ := href J hJ
  have hresult (side : Bool) (he : C = T.midpointChild side) :
      J.oneDimClosedCell ⊆ (T.midpointChild side).oneDimClosedCell ∧
        J.right-J.left ≤ (T.right-T.left)/2 := by
    subst C
    have h := (J.oneDimClosedCell_subset_iff_endpoints _).mp hsub
    exact ⟨hsub,(sub_le_sub h.2 h.1).trans_eq (T.midpointChild_length side)⟩
  rw [P.cells_splitMarkedCellsInternal {T}] at hC
  obtain ⟨D,hD,hmem⟩ := List.mem_flatMap.mp hC
  by_cases he : D = T
  · subst D
    have hcases : C = T.midpointChild false ∨ C = T.midpointChild true := by simpa using hmem
    exact hcases.elim (fun h => ⟨false,hresult false h⟩) (fun h => ⟨true,hresult true h⟩)
  · have heC : C = D := by simpa [he] using hmem
    subst C
    have h := (J.oneDimClosedCell_subset_iff_endpoints _).mp hsub
    exact (P.cells_interior_disjoint D T hD hT he x
      ⟨lt_of_le_of_lt h.1 hxJ.1,lt_of_lt_of_le hxJ.2 h.2⟩ hxT).elim

end SpaceTimeOptimality.Optimality.OneDimForestMesh

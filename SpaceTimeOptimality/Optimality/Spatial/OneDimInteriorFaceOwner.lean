module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestInteriorFaceCoordinates
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

public section

open Set

namespace SpaceTimeOptimality.Optimality

private theorem oneDimRightOwnerExists
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (L : SpatialInterval)
    (hL : L ∈ M.cells) (x : ℝ) (hLright : L.right = x)
    (hxright : x < domain.right) :
    ∃ R ∈ M.cells, R.left = x := by
  classical
  let C : Set ℝ := ⋃ c ∈ M.cells.toFinset,
    if x ≤ c.left then Icc c.left c.right else ∅
  have hCclosed : IsClosed C := by
    apply isClosed_biUnion_finset
    intro c hc
    by_cases h : x ≤ c.left
    · simp only [if_pos h]
      exact isClosed_Icc
    · simp only [if_neg h]
      exact isClosed_empty
  have hsub : Ioo x domain.right ⊆ C := by
    intro y hy
    have hyDom : y ∈ Icc domain.left domain.right := by
      have hLinside := M.cell_inside L hL
      exact ⟨by linarith [hLinside.1, L.left_lt_right, hLright, hy.1], hy.2.le⟩
    obtain ⟨c, hc, hyc⟩ := (M.cells_cover_iff y).mp hyDom
    have hxle : x ≤ c.left := by
      by_contra h
      have hclt : c.left < x := lt_of_not_ge h
      have hxc : x ∈ Icc c.left c.right := ⟨hclt.le, by linarith [hy.1, hyc.2]⟩
      have hxL : x ∈ Icc L.left L.right := by
        rw [← hLright]
        exact ⟨L.left_lt_right.le, le_rfl⟩
      by_cases hLc : L = c
      · subst c
        linarith [hyc.2, hy.1, hLright]
      · rcases M.cells_intersection_endpoint L c hL hc hLc x hxL hxc with h | h
        · linarith [h.1, hclt, hLright]
        · linarith [h.2, hy.1, hyc.2]
    change y ∈ ⋃ c ∈ M.cells.toFinset,
      if x ≤ c.left then Icc c.left c.right else ∅
    refine mem_biUnion (List.mem_toFinset.mpr hc) ?_
    simp [hxle, hyc]
  have hxclosure : x ∈ closure (Ioo x domain.right) := by
    rw [closure_Ioo (ne_of_lt hxright)]
    exact ⟨le_rfl, hxright.le⟩
  have hxC : x ∈ C := (closure_minimal hsub hCclosed) hxclosure
  change x ∈ ⋃ c ∈ M.cells.toFinset,
    if x ≤ c.left then Icc c.left c.right else ∅ at hxC
  simp only [Set.mem_iUnion] at hxC
  obtain ⟨R, hRfin, hRx⟩ := hxC
  have hR : R ∈ M.cells := List.mem_toFinset.mp hRfin
  by_cases hxle : x ≤ R.left
  · have hRx' : x ∈ Icc R.left R.right := by
      simpa only [if_pos hxle] using hRx
    exact ⟨R, hR, le_antisymm hRx'.1 hxle⟩
  · simp only [if_neg hxle] at hRx
    simp at hRx

private theorem oneDimRightEndpointUnique
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (L L' : SpatialInterval) (hL : L ∈ M.cells) (hL' : L' ∈ M.cells)
    (x : ℝ) (hLx : L.right = x) (hL'x : L'.right = x) : L = L' := by
  by_contra hne
  have hxL : x ∈ Icc L.left L.right := by
    rw [← hLx]
    exact ⟨L.left_lt_right.le, le_rfl⟩
  have hxL' : x ∈ Icc L'.left L'.right := by
    rw [← hL'x]
    exact ⟨L'.left_lt_right.le, le_rfl⟩
  rcases M.cells_intersection_endpoint L L' hL hL' hne x hxL hxL' with h | h
  · linarith [h.1, L'.left_lt_right, hLx, hL'x]
  · linarith [h.1, L.left_lt_right, hLx, hL'x]

private theorem oneDimLeftEndpointUnique
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (R R' : SpatialInterval) (hR : R ∈ M.cells) (hR' : R' ∈ M.cells)
    (x : ℝ) (hRx : R.left = x) (hR'x : R'.left = x) : R = R' := by
  by_contra hne
  have hxR : x ∈ Icc R.left R.right := by
    rw [← hRx]
    exact ⟨le_rfl, R.left_lt_right.le⟩
  have hxR' : x ∈ Icc R'.left R'.right := by
    rw [← hR'x]
    exact ⟨le_rfl, R'.left_lt_right.le⟩
  rcases M.cells_intersection_endpoint R R' hR hR' hne x hxR hxR' with h | h
  · linarith [h.1, R.left_lt_right, hRx, hR'x]
  · linarith [h.1, R'.left_lt_right, hRx, hR'x]

theorem oneDimInteriorFace_owner_existsUnique
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (M : OneDimForestMesh domain rootCount) (x : ℝ) :
    x ∈ M.interiorFaceCoordinates ↔
      ∃! LR : SpatialInterval × SpatialInterval,
        LR.1 ∈ M.cells ∧ LR.2 ∈ M.cells ∧
          LR.1.right = x ∧ LR.2.left = x := by
  classical
  constructor
  · intro hx
    have hx' : x ∈ (M.cells.toFinset.image SpatialInterval.right).filter
        (fun y => domain.left < y ∧ y < domain.right) := hx
    have hxI : domain.left < x ∧ x < domain.right := (Finset.mem_filter.mp hx').2
    obtain ⟨L, hLfin, hLright⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx').1
    have hL : L ∈ M.cells := List.mem_toFinset.mp hLfin
    obtain ⟨R, hR, hRleft⟩ := oneDimRightOwnerExists M L hL x hLright hxI.2
    refine ⟨(L, R), ⟨hL, hR, hLright, hRleft⟩, ?_⟩
    rintro ⟨L', R'⟩ ⟨hL', hR', hL'right, hR'left⟩
    have heqL := oneDimRightEndpointUnique M L' L hL' hL x hL'right hLright
    have heqR := oneDimLeftEndpointUnique M R' R hR' hR x hR'left hRleft
    cases heqL
    cases heqR
    rfl
  · rintro ⟨⟨L, R⟩, ⟨hL, hR, hLright, hRleft⟩, _⟩
    have hinsideL := M.cell_inside L hL
    have hinsideR := M.cell_inside R hR
    have hleft : domain.left < x := by linarith [L.left_lt_right]
    have hright : x < domain.right := by linarith [R.left_lt_right]
    change x ∈ (M.cells.toFinset.image SpatialInterval.right).filter
      (fun y => domain.left < y ∧ y < domain.right)
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_image.mpr
      exact ⟨L, List.mem_toFinset.mpr hL, hLright⟩
    · exact ⟨hleft, hright⟩

end SpaceTimeOptimality.Optimality

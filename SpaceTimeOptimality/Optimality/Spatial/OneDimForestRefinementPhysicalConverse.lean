module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinementPhysicalForward
public import SpaceTimeOptimality.Optimality.Spatial.OneDimDyadicContainmentPrefix

public section

namespace SpaceTimeOptimality.Optimality

/-- A positive fine descendant contained in another root's descendant has the same root. -/
theorem SpatialInterval.oneDimForestCell_root_eq_of_Icc_subset
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (fineRoot coarseRoot : Fin rootCount.val) (finePath coarsePath : List Bool)
    (h : Set.Icc (domain.oneDimForestCell rootCount fineRoot finePath).left
          (domain.oneDimForestCell rootCount fineRoot finePath).right ⊆
        Set.Icc (domain.oneDimForestCell rootCount coarseRoot coarsePath).left
          (domain.oneDimForestCell rootCount coarseRoot coarsePath).right) :
    fineRoot = coarseRoot := by
  let c := domain.oneDimForestCell rootCount fineRoot finePath
  let d := domain.oneDimForestCell rootCount coarseRoot coarsePath
  let x := (c.left + c.right) / 2
  have hxc : x ∈ Set.Ioo c.left c.right := by
    dsimp [x]
    constructor <;> linarith [c.left_lt_right]
  have hleft : d.left ≤ c.left :=
    (h ⟨le_refl _, le_of_lt c.left_lt_right⟩).1
  have hright : c.right ≤ d.right :=
    (h ⟨le_of_lt c.left_lt_right, le_refl _⟩).2
  have hxd : x ∈ Set.Ioo d.left d.right :=
    ⟨lt_of_le_of_lt hleft hxc.1, lt_of_lt_of_le hxc.2 hright⟩
  have hcRoot :=
    (domain.uniformRoot rootCount fineRoot).dyadicDescendant_inside finePath
  have hdRoot :=
    (domain.uniformRoot rootCount coarseRoot).dyadicDescendant_inside coarsePath
  have hxFineRoot : x ∈ Set.Ioo
      (domain.uniformRoot rootCount fineRoot).left
      (domain.uniformRoot rootCount fineRoot).right :=
    ⟨lt_of_le_of_lt hcRoot.1 hxc.1, lt_of_lt_of_le hxc.2 hcRoot.2⟩
  have hxCoarseRoot : x ∈ Set.Ioo
      (domain.uniformRoot rootCount coarseRoot).left
      (domain.uniformRoot rootCount coarseRoot).right :=
    ⟨lt_of_le_of_lt hdRoot.1 hxd.1, lt_of_lt_of_le hxd.2 hdRoot.2⟩
  by_contra hroots
  exact domain.uniformRoots_interior_disjoint rootCount fineRoot coarseRoot
    hroots x hxFineRoot hxCoarseRoot

/-- Physical leaf containment forces pointwise midpoint-tree refinement. -/
theorem OneDimForestMesh.structurallyRefines_of_cells_contained
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount)
    (h : ∀ c ∈ N.cells, ∃ d ∈ M.cells,
      Set.Icc c.left c.right ⊆ Set.Icc d.left d.right) :
    M.StructurallyRefines N := by
  intro root
  apply OneDimTreeRefines.of_fine_leaf_extends_coarse_leaf
    (M.refinement root) (N.refinement root)
  intro q hq
  let c := domain.oneDimForestCell rootCount root q
  have hc : c ∈ N.cells := by
    apply List.mem_flatMap.mpr
    refine ⟨root, by simp, ?_⟩
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  obtain ⟨d, hd, hcd⟩ := h c hc
  obtain ⟨coarseRoot, _, hd'⟩ := List.mem_flatMap.mp hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd'
  have hroot : root = coarseRoot :=
    domain.oneDimForestCell_root_eq_of_Icc_subset rootCount
      root coarseRoot q p hcd
  subst coarseRoot
  obtain ⟨suffix, hqeq⟩ :=
    (domain.uniformRoot rootCount root).dyadicDescendant_prefix_of_Icc_subset
      p q (by simpa [c, SpatialInterval.oneDimForestCell] using hcd)
  exact ⟨p, hp, suffix, hqeq⟩

end SpaceTimeOptimality.Optimality

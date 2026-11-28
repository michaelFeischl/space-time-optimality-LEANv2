module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshDisjoint
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestTwoToOneGraded
public import Mathlib.Order.Interval.Set.Disjoint

/-! Physical 2:1 grading of common midpoint refinements in one dimension. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality

private theorem leafPaths_join_mem_left_or_right (A B : BinaryTree Unit) (path : List Bool)
    (h : path ∈ OneDimForestMesh.cells.leafPaths (OneDimTreeRefines.join A B)) :
    path ∈ OneDimForestMesh.cells.leafPaths A ∨
      path ∈ OneDimForestMesh.cells.leafPaths B := by
  induction A generalizing B path with
  | nil => exact Or.inr (by simpa [OneDimTreeRefines.join] using h)
  | node _ l r ihl ihr =>
    cases B with
    | nil => exact Or.inl (by simpa [OneDimTreeRefines.join] using h)
    | node _ l' r' =>
      simp only [OneDimTreeRefines.join, OneDimForestMesh.cells.leafPaths,
        List.mem_append, List.mem_map] at h
      rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
      · rcases ihl l' q hq with hq' | hq'
        · exact Or.inl (by simp [OneDimForestMesh.cells.leafPaths,hq'])
        · exact Or.inr (by simp [OneDimForestMesh.cells.leafPaths,hq'])
      · rcases ihr r' q hq with hq' | hq'
        · exact Or.inl (by simp [OneDimForestMesh.cells.leafPaths,hq'])
        · exact Or.inr (by simp [OneDimForestMesh.cells.leafPaths,hq'])

/-- Every physical leaf of a tree join was already a physical leaf of one
operand. The other operand may have a larger leaf containing it. -/
theorem OneDimForestMesh.mem_cells_treeJoin_left_or_right
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain roots) (c : SpatialInterval)
    (hc : c ∈ (M.treeJoin N).cells) : c ∈ M.cells ∨ c ∈ N.cells := by
  obtain ⟨root,_,hc'⟩ := List.mem_flatMap.mp hc
  obtain ⟨path,hpath,hc⟩ := List.mem_map.mp hc'
  subst c
  rcases leafPaths_join_mem_left_or_right (M.refinement root) (N.refinement root)
      path hpath with hp | hp
  · exact Or.inl (List.mem_flatMap.mpr ⟨root,by simp,List.mem_map.mpr ⟨path,hp,rfl⟩⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨root,by simp,List.mem_map.mpr ⟨path,hp,rfl⟩⟩)

private theorem cells_open_disjoint
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain roots) (c d : SpatialInterval)
    (hc : c ∈ M.cells) (hd : d ∈ M.cells) (hne : c ≠ d) :
    Disjoint (Ioo c.left c.right) (Ioo d.left d.right) := by
  apply Set.disjoint_left.mpr
  intro x hxc hxd
  exact M.cells_interior_disjoint c d hc hd hne x hxc hxd

private theorem cells_nonoverlap_of_left_lt
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain roots) (c d : SpatialInterval)
    (hc : c ∈ M.cells) (hd : d ∈ M.cells)
    (hleft : c.left < d.left) : c.right ≤ d.left := by
  have hne : c ≠ d := by intro h; subst d; exact (lt_irrefl _ hleft)
  have hdis := (Ioo_disjoint_Ioo).mp (cells_open_disjoint M c d hc hd hne)
  rw [max_eq_right hleft.le] at hdis
  rcases (min_le_iff.mp hdis) with h | h
  · exact h
  · exact (not_le_of_gt d.left_lt_right h).elim

private theorem cells_nonoverlap_of_right_gt
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain roots) (c d : SpatialInterval)
    (hc : c ∈ M.cells) (hd : d ∈ M.cells)
    (hright : d.right < c.right) : d.right ≤ c.left := by
  have hne : c ≠ d := by intro h; subst d; exact (lt_irrefl _ hright)
  have hdis := (Ioo_disjoint_Ioo).mp (cells_open_disjoint M c d hc hd hne)
  rw [min_eq_right hright.le] at hdis
  rcases (le_max_iff.mp hdis) with h | h
  · exact h
  · exact (not_le_of_gt d.left_lt_right h).elim

/-- If a finer mesh has two adjacent cells and its right cell is already a
coarse graded leaf, the left fine length is at most twice that right length. -/
private theorem length_left_le_twice_of_right_source
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (S U : OneDimForestMesh domain roots) (href : S.Refines U)
    (hgraded : S.IsTwoToOneGraded)
    (a b : SpatialInterval) (hab : U.AreAdjacentCells a b)
    (hb : b ∈ S.cells) : a.right-a.left ≤ 2*(b.right-b.left) := by
  obtain ⟨c,hc,hsub⟩ := href a hab.1
  have he := (a.oneDimClosedCell_subset_iff_endpoints c).mp hsub
  have hlen : a.right-a.left ≤ c.right-c.left := sub_le_sub he.2 he.1
  rcases hab.2.2 with hright | hleft
  · have hclt : c.left < b.left := lt_of_le_of_lt he.1 (a.left_lt_right.trans_eq hright)
    have hcr : c.right = b.left := le_antisymm
      (cells_nonoverlap_of_left_lt S c b hc hb hclt) (hright ▸ he.2)
    have hadj : S.AreAdjacentCells c b := ⟨hc,hb,Or.inl hcr⟩
    exact hlen.trans (hgraded c b hadj).1
  · have hbrlt : b.right < c.right := (hleft.trans_lt a.left_lt_right).trans_le he.2
    have hcl : c.left = b.right := le_antisymm (he.1.trans_eq hleft.symm)
      (cells_nonoverlap_of_right_gt S c b hc hb hbrlt)
    have hadj : S.AreAdjacentCells c b := ⟨hc,hb,Or.inr hcl.symm⟩
    exact hlen.trans (hgraded c b hadj).1

/-- The common midpoint-tree refinement of two physically 2:1 graded interval
meshes remains physically 2:1 graded, including cross-operand adjacencies. -/
theorem OneDimForestMesh.treeJoin_isTwoToOneGraded
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain roots)
    (hM : M.IsTwoToOneGraded) (hN : N.IsTwoToOneGraded) :
    (M.treeJoin N).IsTwoToOneGraded := by
  intro a b hab
  have ha := M.mem_cells_treeJoin_left_or_right N a hab.1
  have hb := M.mem_cells_treeJoin_left_or_right N b hab.2.1
  constructor
  · rcases hb with hb | hb
    · exact length_left_le_twice_of_right_source M (M.treeJoin N)
        (M.refines_treeJoin_left N) hM a b hab hb
    · exact length_left_le_twice_of_right_source N (M.treeJoin N)
        (M.refines_treeJoin_right N) hN a b hab hb
  · have hba : (M.treeJoin N).AreAdjacentCells b a := by
      refine ⟨hab.2.1,hab.1,?_⟩
      rcases hab.2.2 with h | h
      · exact Or.inr h
      · exact Or.inl h
    rcases ha with ha | ha
    · exact length_left_le_twice_of_right_source M (M.treeJoin N)
        (M.refines_treeJoin_left N) hM b a hba ha
    · exact length_left_le_twice_of_right_source N (M.treeJoin N)
        (M.refines_treeJoin_right N) hN b a hba ha

/-- The three stored neighboring one-dimensional trees used on each overlay
slab retain the same physical two-to-one grading. -/
theorem OneDimForestMesh.treeJoin_three_isTwoToOneGraded
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (M₀ M₁ M₂ : OneDimForestMesh domain roots)
    (h₀ : M₀.IsTwoToOneGraded) (h₁ : M₁.IsTwoToOneGraded)
    (h₂ : M₂.IsTwoToOneGraded) :
    ((M₀.treeJoin M₁).treeJoin M₂).IsTwoToOneGraded :=
  (M₀.treeJoin M₁).treeJoin_isTwoToOneGraded M₂
    (M₀.treeJoin_isTwoToOneGraded M₁ h₀ h₁) h₂

end SpaceTimeOptimality.Optimality

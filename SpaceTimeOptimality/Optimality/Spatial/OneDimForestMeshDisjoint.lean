module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformRootCover
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith

public section

namespace SpaceTimeOptimality.Optimality

/-- Either midpoint child stays inside its parent interval. -/
theorem SpatialInterval.midpointChild_inside (I : SpatialInterval) (side : Bool) :
    I.left ≤ (I.midpointChild side).left ∧
      (I.midpointChild side).right ≤ I.right := by
  cases side <;> simp [SpatialInterval.midpointChild] <;>
    linarith [I.left_lt_right]

/-- Every finite midpoint descendant stays inside its root interval. -/
theorem SpatialInterval.dyadicDescendant_inside (I : SpatialInterval)
    (path : List Bool) :
    I.left ≤ (I.dyadicDescendant path).left ∧
      (I.dyadicDescendant path).right ≤ I.right := by
  induction path generalizing I with
  | nil => simp [SpatialInterval.dyadicDescendant]
  | cons side rest ih =>
      have hchild := I.midpointChild_inside side
      have hrest := ih (I.midpointChild side)
      change I.left ≤ ((I.midpointChild side).dyadicDescendant rest).left ∧
        ((I.midpointChild side).dyadicDescendant rest).right ≤ I.right
      exact ⟨le_trans hchild.1 hrest.1, le_trans hrest.2 hchild.2⟩

/-- Distinct leaf paths of one finite tree have disjoint open physical interiors. -/
theorem OneDimForestMesh.leafPaths_interior_disjoint (tree : BinaryTree Unit)
    (I : SpatialInterval) (p q : List Bool)
    (hp : p ∈ OneDimForestMesh.cells.leafPaths tree)
    (hq : q ∈ OneDimForestMesh.cells.leafPaths tree)
    (hne : p ≠ q) (x : ℝ)
    (hxp : x ∈ Set.Ioo (I.dyadicDescendant p).left
      (I.dyadicDescendant p).right)
    (hxq : x ∈ Set.Ioo (I.dyadicDescendant q).left
      (I.dyadicDescendant q).right) : False := by
  induction tree generalizing I p q with
  | nil =>
      simp [OneDimForestMesh.cells.leafPaths] at hp hq
      subst p
      subst q
      exact hne rfl
  | node _ left right ihLeft ihRight =>
      simp only [OneDimForestMesh.cells.leafPaths,
        List.mem_append, List.mem_map] at hp hq
      rcases hp with ⟨p', hp', hpEq⟩ | ⟨p', hp', hpEq⟩
      · rcases hq with ⟨q', hq', hqEq⟩ | ⟨q', hq', hqEq⟩
        · subst p
          subst q
          have hne' : p' ≠ q' := by
            intro heq
            exact hne (congrArg (fun r => false :: r) heq)
          apply ihLeft (I.midpointChild false) p' q' hp' hq' hne'
          · simpa [SpatialInterval.dyadicDescendant] using hxp
          · simpa [SpatialInterval.dyadicDescendant] using hxq
        · subst p
          subst q
          have hleft := (I.midpointChild false).dyadicDescendant_inside p'
          have hright := (I.midpointChild true).dyadicDescendant_inside q'
          have hmid : (I.midpointChild false).right ≤
              (I.midpointChild true).left := by
            simp [SpatialInterval.midpointChild]
          have hpInterior : x ∈ Set.Ioo
              ((I.midpointChild false).dyadicDescendant p').left
              ((I.midpointChild false).dyadicDescendant p').right := by
            simpa [SpatialInterval.dyadicDescendant] using hxp
          have hqInterior : x ∈ Set.Ioo
              ((I.midpointChild true).dyadicDescendant q').left
              ((I.midpointChild true).dyadicDescendant q').right := by
            simpa [SpatialInterval.dyadicDescendant] using hxq
          have hbound := le_trans hleft.2 (le_trans hmid hright.1)
          exact not_lt_of_ge (le_trans hbound (le_of_lt hqInterior.1))
            hpInterior.2
      · rcases hq with ⟨q', hq', hqEq⟩ | ⟨q', hq', hqEq⟩
        · subst p
          subst q
          have hleft := (I.midpointChild false).dyadicDescendant_inside q'
          have hright := (I.midpointChild true).dyadicDescendant_inside p'
          have hmid : (I.midpointChild false).right ≤
              (I.midpointChild true).left := by
            simp [SpatialInterval.midpointChild]
          have hpInterior : x ∈ Set.Ioo
              ((I.midpointChild true).dyadicDescendant p').left
              ((I.midpointChild true).dyadicDescendant p').right := by
            simpa [SpatialInterval.dyadicDescendant] using hxp
          have hqInterior : x ∈ Set.Ioo
              ((I.midpointChild false).dyadicDescendant q').left
              ((I.midpointChild false).dyadicDescendant q').right := by
            simpa [SpatialInterval.dyadicDescendant] using hxq
          have hbound := le_trans hleft.2 (le_trans hmid hright.1)
          exact not_lt_of_ge (le_trans hbound (le_of_lt hpInterior.1))
            hqInterior.2
        · subst p
          subst q
          have hne' : p' ≠ q' := by
            intro heq
            exact hne (congrArg (fun r => true :: r) heq)
          apply ihRight (I.midpointChild true) p' q' hp' hq' hne'
          · simpa [SpatialInterval.dyadicDescendant] using hxp
          · simpa [SpatialInterval.dyadicDescendant] using hxq

/-- Distinct physical cells of a one-dimensional forest mesh have disjoint interiors. -/
theorem OneDimForestMesh.cells_interior_disjoint
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (c d : SpatialInterval)
    (hc : c ∈ M.cells) (hd : d ∈ M.cells) (hcd : c ≠ d) (x : ℝ)
    (hxc : x ∈ Set.Ioo c.left c.right)
    (hxd : x ∈ Set.Ioo d.left d.right) : False := by
  obtain ⟨r, _, hc'⟩ := List.mem_flatMap.mp hc
  obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hc'
  obtain ⟨s, _, hd'⟩ := List.mem_flatMap.mp hd
  obtain ⟨q, hq, hqd⟩ := List.mem_map.mp hd'
  subst c
  subst d
  by_cases hrs : r = s
  · subst s
    have hpq : p ≠ q := by
      intro heq
      exact hcd (by simp [heq])
    exact OneDimForestMesh.leafPaths_interior_disjoint
      (M.refinement r) (domain.uniformRoot rootCount r)
      p q hp hq hpq x hxc hxd
  · have hpr := (domain.uniformRoot rootCount r).dyadicDescendant_inside p
    have hqs := (domain.uniformRoot rootCount s).dyadicDescendant_inside q
    have hxr : x ∈ Set.Ioo (domain.uniformRoot rootCount r).left
        (domain.uniformRoot rootCount r).right :=
      ⟨lt_of_le_of_lt hpr.1 hxc.1, lt_of_lt_of_le hxc.2 hpr.2⟩
    have hxs : x ∈ Set.Ioo (domain.uniformRoot rootCount s).left
        (domain.uniformRoot rootCount s).right :=
      ⟨lt_of_le_of_lt hqs.1 hxd.1, lt_of_lt_of_le hxd.2 hqs.2⟩
    exact domain.uniformRoots_interior_disjoint rootCount r s hrs x hxr hxs

end SpaceTimeOptimality.Optimality

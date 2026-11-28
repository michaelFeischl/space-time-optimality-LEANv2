module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshDisjoint

public section

namespace SpaceTimeOptimality.Optimality

/-- Following further midpoint choices gives a subinterval of the prefix cell. -/
theorem SpatialInterval.dyadicDescendant_append_inside
    (I : SpatialInterval) (pre suffix : List Bool) :
    (I.dyadicDescendant pre).left ≤
      (I.dyadicDescendant (pre ++ suffix)).left ∧
    (I.dyadicDescendant (pre ++ suffix)).right ≤
      (I.dyadicDescendant pre).right := by
  simpa [SpatialInterval.dyadicDescendant, List.foldl_append] using
    (I.dyadicDescendant pre).dyadicDescendant_inside suffix

/-- The closed physical cell for an extended path lies in its prefix cell. -/
theorem SpatialInterval.dyadicDescendant_append_Icc_subset
    (I : SpatialInterval) (pre suffix : List Bool) :
    Set.Icc (I.dyadicDescendant (pre ++ suffix)).left
        (I.dyadicDescendant (pre ++ suffix)).right ⊆
      Set.Icc (I.dyadicDescendant pre).left
        (I.dyadicDescendant pre).right := by
  intro x hx
  have h := I.dyadicDescendant_append_inside pre suffix
  exact ⟨le_trans h.1 hx.1, le_trans hx.2 h.2⟩

end SpaceTimeOptimality.Optimality

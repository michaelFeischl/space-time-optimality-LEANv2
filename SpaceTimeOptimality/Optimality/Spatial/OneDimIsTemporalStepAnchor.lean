module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefines
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionStep
public import SpaceTimeOptimality.Optimality.Semantics.EqualChildSlab
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab

public section

namespace SpaceTimeOptimality.Optimality

/-- One equal temporal subdivision: each actual new child inherits its split
parent's spatial mesh and may refine it independently; unchanged slabs retain
their exact spatial meshes. -/
@[expose] def OneDimSpaceTimeMesh.IsTemporalStep
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (k : {k : ℕ // 2 ≤ k}) : Prop :=
  P.time.IsEqualMSectionStep Q.time k ∧
    ∃ split : Fin P.time.slabCount,
      Set.range Q.time.cut =
        Set.range P.time.cut ∪ Set.range (P.time.equalChildCut split k) ∧
      ∀ q : Fin Q.time.slabCount,
        ∃ i : Fin P.time.slabCount,
          Q.time.slab q ⊆ P.time.slab i ∧
          (i = split →
            ∃ j : Fin (temporalSubdivisionCount k),
              Q.time.slab q = P.time.equalChildSlab split k j ∧
                (P.spatial split).Refines (Q.spatial q)) ∧
          (i ≠ split →
            Q.time.slab q = P.time.slab i ∧ Q.spatial q = P.spatial i)

end SpaceTimeOptimality.Optimality

module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefines
import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinesFullGeneration
import Mathlib.Data.Finset.Lattice.Fold

public section

namespace SpaceTimeOptimality.Optimality.Provider

/-- One finite height bound for every root tree on every initial time slab. -/
theorem oneDimCommonUniformBase
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    {Q0 : OneDimSpaceTimeMesh domain rootCount tEnd} :
    ∃ gStar : ℕ, ∀ i : Fin Q0.time.slabCount,
      (Q0.spatial i).Refines
        (oneDimUniformGenerationMesh domain rootCount gStar) := by
  let gStar : ℕ :=
    (Finset.univ : Finset (Fin Q0.time.slabCount)).sup fun i =>
      (Finset.univ : Finset (Fin rootCount.val)).sup fun root =>
        ((Q0.spatial i).refinement root).height
  refine ⟨gStar, ?_⟩
  intro i
  apply (Q0.spatial i).refines_uniformGeneration_of_height_le gStar
  intro root
  have hroot : ((Q0.spatial i).refinement root).height ≤
      (Finset.univ : Finset (Fin rootCount.val)).sup (fun r =>
        ((Q0.spatial i).refinement r).height) :=
    Finset.le_sup (s := (Finset.univ : Finset (Fin rootCount.val)))
      (f := fun r => ((Q0.spatial i).refinement r).height)
      (Finset.mem_univ root)
  have hslab : (Finset.univ : Finset (Fin rootCount.val)).sup (fun r =>
      ((Q0.spatial i).refinement r).height) ≤ gStar :=
    Finset.le_sup (s := (Finset.univ : Finset (Fin Q0.time.slabCount)))
      (f := fun j => (Finset.univ : Finset (Fin rootCount.val)).sup
        (fun r => ((Q0.spatial j).refinement r).height))
      (Finset.mem_univ i)
  exact hroot.trans hslab

end SpaceTimeOptimality.Optimality.Provider

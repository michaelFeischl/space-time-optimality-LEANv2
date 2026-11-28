module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchRetainedMemoryInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeMeshV2

/-! The literal three-neighbor spatial realization of an actual retained path.
Endpoint cores are repeated as prescribed by the algorithm. -/

public section

namespace SpaceTimeOptimality.Optimality

@[expose] noncomputable def planeNVBRetainedPathRealization
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {T : {t : ℝ // 0 < t}} {catalog : Finset (ℝ × ℝ)}
    (state : PlaneNVBCappedSearchCatalogState a catalog)
    (Cgrad : {c : ℝ // 1 ≤ c})
    (path : TimePartition.retainedTilings (tEnd := T) state.retainedIntervalsInternal Cgrad) :
    PlaneNVBSpaceTimeMeshV2 Ω r a T := by
  classical
  let node (i : Fin path.val.slabCount) : {q : ℝ × ℝ // q ∈ catalog} :=
    ⟨(path.val.cut i.castSucc, path.val.cut i.succ),
      state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩
  let memory (i : Fin path.val.slabCount) :=
    (state.retainedMemoryOption (node i)).get
      (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))
  let previous (i : Fin path.val.slabCount) : Fin path.val.slabCount :=
    if 0 < i.val then ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else i
  let next (i : Fin path.val.slabCount) : Fin path.val.slabCount :=
    if h : i.val + 1 < path.val.slabCount then ⟨i.val + 1, h⟩ else i
  exact ⟨path.val, fun i =>
    (((memory (previous i)).mesh).overlay (memory i).mesh).overlay (memory (next i)).mesh⟩

end SpaceTimeOptimality.Optimality

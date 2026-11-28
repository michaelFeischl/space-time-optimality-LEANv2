module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimNeighborOverlayCountInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeAdmissibilityInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorMeshCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellCompact
public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildCutProperties

/-! Reduced cells of the three-neighbor realization satisfy the physical
reverse CFL bound when the stopping meshes refine the prescribed floors. -/

public section

namespace SpaceTimeOptimality.Optimality

private theorem overlayPrevIndex_of_succ {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    overlayPrevIndex (⟨i.val + 1, hi⟩ : Fin n) = i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let j : Fin n := ⟨i.val, by omega⟩
    change overlayPrevIndex j.succ = i
    simp only [overlayPrevIndex, Fin.cases_succ]
    exact Fin.ext rfl

/-- Each stored stopping mesh is contained in the reduced mesh of the
three-neighbor realization on its own slab. -/
theorem OneDimSpaceTimeMesh.refines_neighborOverlay_reducedSpatial
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (M : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin M.time.slabCount) : (M.spatial i).Refines (M.neighborOverlayInternal.reducedSpatial i) := by
  have hself : (M.spatial i).Refines (M.neighborOverlayInternal.spatial i) :=
    OneDimForestMesh.refines_trans (OneDimForestMesh.refines_treeJoin_right _ _)
      (OneDimForestMesh.refines_treeJoin_left _ _)
  by_cases h : i.val + 1 < M.time.slabCount
  · rw [M.neighborOverlayInternal.reducedSpatial_of_successor i h]
    apply OneDimForestMesh.refines_treeMeet_greatest hself
    change (M.spatial i).Refines (((M.spatial (overlayPrevIndex ⟨i.val + 1, h⟩)).treeJoin _).treeJoin _)
    rw [overlayPrevIndex_of_succ i h]
    exact OneDimForestMesh.refines_trans (OneDimForestMesh.refines_treeJoin_left _ _)
      (OneDimForestMesh.refines_treeJoin_left _ _)
  · rwa [M.neighborOverlayInternal.reducedSpatial_of_final i h]

private theorem le_foldl_max_of_mem {x : ℝ} (s : List ℝ) (hx : x ∈ s) (z : ℝ) :
    x ≤ s.foldl max z := by
  have hinit (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
    induction l generalizing a with
    | nil => exact le_rfl
    | cons b tail ih => exact (le_max_left a b).trans (ih (max a b))
  induction s generalizing z with
  | nil => simp at hx
  | cons b tail ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (le_max_right z x).trans (hinit tail (max z x))
    · exact ih hx' (max z b)

/-- A forward-graded time tiling with stopping meshes refining the actual
first admissible uniform floors realizes an admissible raw space-time mesh. -/
theorem OneDimSpaceTimeMesh.neighborOverlay_isAdmissible_of_uniformFloors
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (M : OneDimSpaceTimeMesh domain rootCount tEnd)
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (hgraded : M.time.IsForwardGraded Cgrad)
    (hfloors : ∀ i, (OneDimUniformFloor.mesh domain rootCount gStar Cgrad CrCFL
      ⟨M.time.slabLength i, M.time.slabLength_pos i⟩).Refines (M.spatial i)) :
    M.neighborOverlayInternal.IsAdmissible Cgrad CrCFL := by
  constructor
  · intro i h
    change i.val + 1 < M.time.slabCount at h
    exact hgraded i ⟨i.val + 1, h⟩ (by simp [TimePartition.successor, h])
  · intro i cell hc
    let s : {t : ℝ // 0 < t} := ⟨M.time.slabLength i, M.time.slabLength_pos i⟩
    let G := OneDimUniformFloor.mesh domain rootCount gStar Cgrad CrCFL s
    have hG : G.Refines (M.neighborOverlayInternal.reducedSpatial i) :=
      OneDimForestMesh.refines_trans (hfloors i) (M.refines_neighborOverlay_reducedSpatial i)
    obtain ⟨parent, hp, hinside⟩ := hG cell hc
    obtain ⟨q, _, _, _, hmax, _⟩ :=
      (OneDimUniformFloor.mesh_iff_firstPhysicalFloor domain rootCount gStar Cgrad CrCFL s G).mpr rfl
    have hpar := le_foldl_max_of_mem (G.cells.map fun c => (Metric.diam c.oneDimClosedCell)^2)
      (List.mem_map.mpr ⟨parent,hp,rfl⟩) 0
    have hd := Metric.diam_mono hinside parent.oneDimClosedCell_isCompact.isBounded
    have hall := (pow_le_pow_left₀ Metric.diam_nonneg hd 2).trans (hpar.trans hmax)
    exact hall.trans (div_le_self (mul_nonneg CrCFL.property.le s.property.le) Cgrad.property)

end SpaceTimeOptimality.Optimality

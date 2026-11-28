module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationPhysicalMax
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationMonotone

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider

theorem mesh_iff_firstPhysicalFloor
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {gStar : ℕ} {Cgrad : {c : ℝ // 1 ≤ c}}
    {CrCFL : {c : ℝ // 0 < c}} {s : {t : ℝ // 0 < t}}
    {N : OneDimForestMesh domain rootCount} :
    let maxSq : OneDimForestMesh domain rootCount → ℝ := fun M =>
      (M.cells.map fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0
    (∃ q : ℕ,
      N = oneDimUniformGenerationMesh domain rootCount (gStar + q) ∧
      N.cells ≠ [] ∧
      (oneDimUniformGenerationMesh domain rootCount gStar).Refines N ∧
      maxSq N ≤ CrCFL.val * s.val / Cgrad.val ∧
      (∀ p < q,
        ¬ maxSq (oneDimUniformGenerationMesh domain rootCount (gStar + p)) ≤
          CrCFL.val * s.val / Cgrad.val)) ↔
      N = mesh domain rootCount gStar Cgrad CrCFL s := by
  let q₀ := offset domain rootCount gStar Cgrad CrCFL s
  let M := mesh domain rootCount gStar Cgrad CrCFL s
  let P : OneDimForestMesh domain rootCount → Prop := fun N =>
    let maxSq : OneDimForestMesh domain rootCount → ℝ := fun M =>
      (M.cells.map fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0
    ∃ q : ℕ,
      N = oneDimUniformGenerationMesh domain rootCount (gStar + q) ∧
      N.cells ≠ [] ∧
      (oneDimUniformGenerationMesh domain rootCount gStar).Refines N ∧
      maxSq N ≤ CrCFL.val * s.val / Cgrad.val ∧
      (∀ p < q,
        ¬ maxSq (oneDimUniformGenerationMesh domain rootCount (gStar + p)) ≤
          CrCFL.val * s.val / Cgrad.val)
  have hM : P M := by
    have hq :=
      (qualifies_minimal_iff_eq_offset domain rootCount gStar Cgrad CrCFL s q₀).mpr rfl
    change ∃ q : ℕ,
      M = oneDimUniformGenerationMesh domain rootCount (gStar + q) ∧
      M.cells ≠ [] ∧
      (oneDimUniformGenerationMesh domain rootCount gStar).Refines M ∧
      (M.cells.map fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0 ≤
        CrCFL.val * s.val / Cgrad.val ∧
      (∀ p < q,
        ¬ ((oneDimUniformGenerationMesh domain rootCount (gStar + p)).cells.map
          fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0 ≤
            CrCFL.val * s.val / Cgrad.val)
    refine ⟨q₀, rfl, M.cells_ne_nil, ?_, ?_, ?_⟩
    · change (oneDimUniformGenerationMesh domain rootCount gStar).Refines
        (oneDimUniformGenerationMesh domain rootCount (gStar + q₀))
      exact oneDimUniformGenerationMesh_refines_of_le domain rootCount
        (Nat.le_add_right gStar q₀)
    · change ((oneDimUniformGenerationMesh domain rootCount (gStar + q₀)).cells.map
        fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0 ≤
          CrCFL.val * s.val / Cgrad.val
      exact (qualifies_iff_physicalMaxSq_le domain rootCount gStar Cgrad
        CrCFL s q₀).mp hq.1
    · intro p hp hmax
      exact hq.2 p hp
        ((qualifies_iff_physicalMaxSq_le domain rootCount gStar Cgrad
          CrCFL s p).mpr hmax)
  obtain ⟨N₀, _, hunique⟩ :=
    meshWellDefined domain rootCount gStar Cgrad CrCFL s
  change P N ↔ N = M
  constructor
  · intro hN
    exact (hunique N hN).trans (hunique M hM).symm
  · intro hN
    simpa only [hN] using hM

end SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider

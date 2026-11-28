module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorOffsetCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationPhysicalMax
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationMonotone

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider

theorem meshWellDefined
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {gStar : ℕ} {Cgrad : {c : ℝ // 1 ≤ c}}
    {CrCFL : {c : ℝ // 0 < c}} {s : {t : ℝ // 0 < t}} :
    ∃! N : OneDimForestMesh domain rootCount,
      let maxSq : OneDimForestMesh domain rootCount → ℝ := fun M =>
        (M.cells.map fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0
      ∃ q : ℕ,
        N = oneDimUniformGenerationMesh domain rootCount (gStar + q) ∧
        N.cells ≠ [] ∧
        (oneDimUniformGenerationMesh domain rootCount gStar).Refines N ∧
        maxSq N ≤ CrCFL.val * s.val / Cgrad.val ∧
        (∀ p < q,
          ¬ maxSq (oneDimUniformGenerationMesh domain rootCount (gStar + p)) ≤
            CrCFL.val * s.val / Cgrad.val) := by
  let q₀ := offset domain rootCount gStar Cgrad CrCFL s
  let U : ℕ → OneDimForestMesh domain rootCount := fun q =>
    oneDimUniformGenerationMesh domain rootCount (gStar + q)
  let maxSq : OneDimForestMesh domain rootCount → ℝ := fun M =>
    (M.cells.map fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0
  have hq₀ :=
    (qualifies_minimal_iff_eq_offset domain rootCount gStar Cgrad CrCFL s q₀).mpr rfl
  refine ⟨U q₀, ?_, ?_⟩
  · refine ⟨q₀, rfl, (U q₀).cells_ne_nil, ?_, ?_, ?_⟩
    · exact oneDimUniformGenerationMesh_refines_of_le domain rootCount
        (Nat.le_add_right gStar q₀)
    · exact (qualifies_iff_physicalMaxSq_le domain rootCount gStar Cgrad
        CrCFL s q₀).mp hq₀.1
    · intro p hp hmax
      exact hq₀.2 p hp
        ((qualifies_iff_physicalMaxSq_le domain rootCount gStar Cgrad
          CrCFL s p).mpr hmax)
  · intro N hN
    obtain ⟨q, hNq, _, _, hmax, hmin⟩ := hN
    have hq : qualifies domain rootCount gStar Cgrad CrCFL s q ∧
        ∀ p < q, ¬ qualifies domain rootCount gStar Cgrad CrCFL s p := by
      constructor
      · exact (qualifies_iff_physicalMaxSq_le domain rootCount gStar Cgrad
          CrCFL s q).mpr (hNq ▸ hmax)
      · intro p hp hqual
        exact hmin p hp
          ((qualifies_iff_physicalMaxSq_le domain rootCount gStar Cgrad
            CrCFL s p).mp hqual)
    have hqeq := (qualifies_minimal_iff_eq_offset domain rootCount gStar
      Cgrad CrCFL s q).mp hq
    simpa [U, q₀, hqeq] using hNq

end SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider

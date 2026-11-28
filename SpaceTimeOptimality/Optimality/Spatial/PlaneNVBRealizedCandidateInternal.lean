module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNeighborOverlayAdmissibleInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialTemporalEstimatorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAllConformingTargetsReachableV2Internal

/-! The planar coarsening candidate has physical cost, a genuine
admissible mesh, and a recomputed Radau solution and temporal indicators. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

/-- Patching only refines physical closed triangles, so every conforming
coarse FE function is also a conforming fine FE function. -/
theorem PlaneNVBMeshV2.feSpace_subset_of_history_internal (M N : Mesh)
    (p : {q : ℕ // 1≤q})
    (history : ∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path) :
    planeNVBConformingFESpace p M⊆planeNVBConformingFESpace p N := by
  rw [← planeNVBConformingFESubmodule_coe_internal,← planeNVBConformingFESubmodule_coe_internal]
  apply heatCellwiseFESubmodule_mono_of_cell_cover_internal
  intro j
  obtain ⟨b,hb,sub⟩ := planeNVB_cell_cover_of_history_inclusion_internal M N history _ (List.get_mem N.val.cells j)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
  exact ⟨i,sub⟩

/-- Every family of stopping trees meeting the core diameter and count
conditions yields an actual solved candidate with at most three budgets
of prisms. Its initial datum is only required on the initial core. -/
theorem PlaneNVBSpaceTimeMeshV2.realizedCandidate_solvedTemporal_internal
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (I₀ : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j+2,by omega⟩ M.time)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (grade : M.time.IsForwardGraded Cg)
    (hcore : ∀ i,∀ c∈(M.spatial i).val.cells,Metric.diam c^2≤Cr.val*M.time.slabLength i)
    (B : ℕ) (hB : M.prismCount≤B) (p : {q : ℕ // 1≤q}) (x : SpatialH10 n₂ Ω)
    (hx : x∈planeNVBConformingFESpace p (M.spatial ⟨0,M.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f) :
    let U := M.neighborOverlayInternal
    U.IsAdmissibleInternal Cg Cr ∧ U.prismCount≤3*B ∧
      ∃! z : (Fin U.time.slabCount → PolynomialModule ℝ (SpatialH10 n₂ Ω)) × (Fin U.time.slabCount → NNReal),
        HeatPhysicalProjectedTimeEquationInternal n₂ Ω U.time j (fun i => planeNVBConformingFESubmoduleInternal p (U.spatial i))
          (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal U.time U.spatial i)) x f z.1 ∧
        ∀ i,IsHeatPhysicalTemporalIndicatorSqInternal n₂ Ω U.time j i (z.1 i) f (z.2 i) := by
  intro U
  have hxU : x∈planeNVBConformingFESpace p (U.spatial ⟨0,U.time.slabCount_pos⟩) := by
    apply PlaneNVBMeshV2.feSpace_subset_of_history_internal _ _ p _ hx
    intro node h
    exact ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl node).mpr (.inl
      (((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl node).mpr (.inr h)))
  exact ⟨M.neighborOverlay_admissible_internal Cg Cr grade hcore,
    M.neighborOverlay_prismCount_bounds_internal.2.trans (Nat.mul_le_mul_left _ hB),
    planeNVB_solvedTemporalIndicators_existsUnique_internal I₀ U.time j hI U.spatial p x hxU f hf⟩

end SpaceTimeOptimality.Optimality

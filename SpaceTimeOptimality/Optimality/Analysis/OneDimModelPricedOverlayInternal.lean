module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelLocalPricedSearchInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimRetainedOverlayRealizationInternal

/-! Realize an affordable path of actual priced heat searches as an admissible
interval competitor. The retained records supply both cost and spatial price. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

/-- A tiling of the actual time forest with affordable retained outcomes realizes
an admissible three-budget overlay. Local costs and spatial price terms are
computed from the stopping forests, using the selected fine Radau solution. -/
theorem oneDimModel_pricedOverlay_internal
    (p : {n : ℕ // 1 ≤ n}) (k : {n : ℕ // 2 ≤ n}) (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (F : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (load : Lp (SpatialL2 ⟨1,by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,by decide⟩ domain.openDomain) (gStar : ℕ)
    (hbase : ∀ j, (P.spatial j).Refines (oneDimUniformGenerationMesh domain roots gStar))
    (M : OneDimSpaceTimeMesh domain roots tEnd) (C : Finset (ℝ × ℝ))
    (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C) (hgraded : M.time.IsForwardGraded Cgrad)
    (hpath : ∀ i : Fin M.time.slabCount, (M.time.cut i.castSucc,M.time.cut i.succ) ∈ C)
    (out : (ℝ × ℝ) → Option (OneDimForestMesh domain roots × (SpatialInterval → NNReal)))
    (ν : Fin M.time.slabCount → SpatialInterval → NNReal)
    (hout : ∀ i : Fin M.time.slabCount, out (M.time.cut i.castSucc,M.time.cut i.succ) = some (M.spatial i,ν i))
    (τ : NNReal) (B : ℕ) (hτ : 0 < τ) (hB : 0 < B) :
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP F load u₀
    let e := oneDimPhysicalSearchWeightInternal F.val p k u load
    let β := τ^2/B
    let key := fun i : Fin M.time.slabCount => (M.time.cut i.castSucc,M.time.cut i.succ)
    let cost := fun I => (out I).elim 0 (fun r => r.1.cells.length)
    let spatialError := fun I => (out I).elim 0 (fun r => oneDimFiniteSearchLeafSumInternal F.val I e r.1)
    (∀ i : Fin M.time.slabCount, OneDimForestMesh.PricedRunInternal
      (oneDimFiniteSearchWeightInternal F.val (key i) e) β B
      (OneDimUniformFloor.mesh domain roots gStar Cgrad CrCFL ⟨M.time.slabLength i,M.time.slabLength_pos i⟩)
      (fun _ => 0) (out (key i))) →
    ∀ (initial localTime : (ℝ × ℝ) → NNReal) (interface : (ℝ × ℝ) → (ℝ × ℝ) → NNReal),
      M.time.tilingPrice initial localTime spatialError interface cost β ≤ τ^2 →
      ∃ U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P,
        U.val = M.neighborOverlayInternal ∧ U.val.prismCount ≤ 3*B := by
  intro u e β key cost spatialError hr initial localTime interface hprice
  have htime := hC.selected_tiling_isEqualMSectionRefinement_internal M.time hpath
  have hfloor i := hr i
  simp only [key,hout] at hfloor
  obtain ⟨U,hU⟩ := OneDimSpaceTimeMesh.exists_admissibleComparisonMesh_neighborOverlay k P M gStar Cgrad CrCFL
    htime hgraded hbase (fun i => (hfloor i).retained_properties_internal.1)
  refine ⟨U,hU,?_⟩
  rw [hU]
  apply M.neighborOverlay_prismCount_le_of_price initial localTime spatialError interface cost τ B hτ hB _ hprice
  intro i
  simp [cost,hout]

end SpaceTimeOptimality.Optimality

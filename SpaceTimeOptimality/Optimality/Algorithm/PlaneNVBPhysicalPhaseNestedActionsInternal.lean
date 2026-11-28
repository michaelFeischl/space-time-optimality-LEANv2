module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalNestedRefinementExistenceInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseStep
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogInternal

/-! Possible nested actions and entry into the genuine catalog search at the fine threshold. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem physical_phase_nested_actions_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let Mesh := P.ComparisonMeshInternal k Cg Cr
    let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
    let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
    let hxQ := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
    let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxQ Q) f hf
    let localSq := fun Q : Mesh => Q.val.physicalLocalIndicatorSq P.time j (hI Q) p x (hxQ Q) f hf
    ∀ A Q : Mesh,0<η A →
    let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A
    (lam.val*η A<η Q → ∀ S : Finset Q.val.BulkTagInternal,
      θ.val*(∑ t,(localSq Q t : ℝ)) ≤ ∑ t∈S,(localSq Q t : ℝ) →
      ∃ V : Mesh,IsPlaneNVBPhysicalNestedRefinement Q.val V.val k Cg Cr S ∧ phase (.inl Q) (.inl V)) ∧
    (η Q≤lam.val*η A → ∃ C : Catalog Q,
      phase (.inl Q) (.inr (.inl ⟨Q,C,⟨P.prismCount,P.prismCount_pos_internal⟩,
          PlaneNVBCappedSearchCatalogState.initial a C.val⟩))) := by
  intro k Mesh Catalog hI hxQ η localSq A Q pos phase
  constructor
  · intro active S bulk
    obtain ⟨V,realized,_⟩ := P.exists_physicalNestedRefinement_comparison_internal k Cg Cr Q S
    exact ⟨V,realized,pos,active,S,bulk,realized⟩
  · intro fine
    obtain ⟨c,hc⟩ := TimePartition.exists_timeForestCatalog_of_refinement (hI Q)
    exact ⟨⟨c,hc⟩,pos,fine,rfl,rfl,rfl⟩

end SpaceTimeOptimality.Optimality

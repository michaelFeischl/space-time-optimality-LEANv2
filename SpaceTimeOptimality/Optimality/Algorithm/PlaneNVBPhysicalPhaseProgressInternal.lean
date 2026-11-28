module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalCoarseningProgressInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseNestedActionsInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseHistoryInternal

/-! Every reachable phase state has a successor or has accepted an actual comparison mesh. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem physical_phase_reachable_progress_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let Mesh := P.ComparisonMeshInternal k Cg Cr
    let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
    let Search := Σ F : Mesh, Σ C : Catalog F, {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
    let hxQ := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
    let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
    let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxQ Q) f hf
    ∀ (A : Mesh) (pos : 0<η A),
      let target : {t : NNReal // 0<t} := ⟨⟨μ.val*η A,(mul_pos μ.property.1 pos).le⟩,mul_pos μ.property.1 pos⟩
      let initialBudget : {b : ℕ // 0<b} := ⟨P.prismCount,P.prismCount_pos_internal⟩
      let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A
      ∀ (z : Mesh ⊕ (Search ⊕ Mesh)),Relation.ReflTransGen phase (.inl A) z →
        (∃ U : Mesh,z=.inr (.inr U)) ∨ ∃ next,phase z next := by
  intro k Mesh Catalog Search hxQ hI η A pos target initialBudget phase z history
  rcases z with Q | inner
  · right
    obtain ⟨mark,start⟩ := physical_phase_nested_actions_internal P j p Cg Cr gStar θ μ lam x hx f hf A Q pos
    by_cases fine : η Q≤lam.val*η A
    · obtain ⟨C,step⟩ := start fine
      exact ⟨_,step⟩
    · let localSq := Q.val.physicalLocalIndicatorSq P.time j (hI Q) p x (hxQ Q) f hf
      have bulk : θ.val*(∑ t,(localSq t : ℝ)) ≤ ∑ t∈(Finset.univ : Finset Q.val.BulkTagInternal),(localSq t : ℝ) := by
        exact mul_le_of_le_one_left (Finset.sum_nonneg (fun t _ => NNReal.coe_nonneg (localSq t))) θ.property.2
      obtain ⟨U,_,step⟩ := mark (lt_of_not_ge fine) Finset.univ bulk
      exact ⟨_,step⟩
  · rcases inner with ⟨F,C,B,s⟩ | U
    · right
      obtain ⟨_,walk⟩ := physical_phase_search_history_internal P j p Cg Cr gStar θ μ lam x hx f hf
        A pos (.inr (.inl ⟨F,C,B,s⟩)) history F C B s rfl
      let coarse := IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x (hxQ F) f hf C gStar Cg Cr target
      have full : Relation.ReflTransGen coarse (.inl (initialBudget,PlaneNVBCappedSearchCatalogState.initial a C.val))
          (.inl (B,s)) :=
        Relation.ReflTransGen.lift Sum.inl (fun _ _ move => move) _ _ walk
      rcases physical_coarsening_progress_internal P j Cg Cr F p x hx f hf C gStar base target initialBudget (B,s) full with
        ⟨⟨B',s'⟩,move⟩ | ⟨raw,move,V,equal⟩
      · exact ⟨.inr (.inl ⟨F,C,B',s'⟩),pos,rfl,move⟩
      · subst raw
        exact ⟨.inr (.inr V),pos,move⟩
    · exact Or.inl ⟨U,rfl⟩

end SpaceTimeOptimality.Optimality

module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedRetainedMeasuredEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedAffordableMinimizerInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBRetainedPathBudgetCountInternal

/-! All minimizing choices pass both tests in the presence of an affordable accurate competitor. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality
variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})

/-- A sufficiently fine comparison mesh that fits within the current budget's
fixed fraction forces every minimizing path to pass both tests, including on
a resumed worklist. The threshold is selected before the competing meshes,
the forcing and every choice in the search. -/
theorem planeNVBCited_affordable_forces_measured_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (hve : PlaneNVBLocalVeeserFamilyInternal a p) (sz : PlaneNVBLocalScottZhangFamilyInternal a p) :
    PlaneNVBCitedUniformReliabilityInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) →
    PlaneNVBCitedUniformQuasiBestInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cs Cg Cr →
    ∀ (T : {t : ℝ // 0<t}) (gStar : ℕ),
    ∃ K : {c : ℝ // 1<c}, ∀ (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
      (F : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr),
    ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      (∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
        ∃ q,PlaneNVBTree.isInternalAt ((F.val.spatial q).val.refinement z.root) z.path) ∧
      ∀ (_ : F.val.UsesMassProjectorStabilityInternal p Cs) (_ : R.FullMassProjectorStabilityAtInternal p Cs)
        (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) P.time F.val.time c})
        (target : {t : NNReal // 0<t}) (budget : {b : ℕ // 0<b}) (start state : PlaneNVBCappedSearchCatalogState a C.val),
      let hxF : x∈planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩) := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) F.property.1 p hx
      let floor := fun I : {q : ℝ × ℝ // q∈C.val} => a.slabFloor gStar Cg Cr
        ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
      let w := planeNVBCatalogSearchCellTruncatedPriceInternal P.time F.val.time F.val.spatial j p x hxF f C
      let initialBudget : {b : ℕ // 0<b} := ⟨P.prismCount,P.prismCount_pos_internal⟩
      start.pending=Finset.univ →
      (∀ node,Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchState a =>
        ∃ label,PlaneNVBCappedSearchEvent (floor node) (w node) target b label e)
        ⟨initialBudget,.ready⟩ ⟨budget,start.stages node⟩) →
      Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchCatalogState a C.val =>
        ∃ label,PlaneNVBCappedSearchCatalogEvent C.val floor w target budget b label e) start state →
      state.pending=∅ →
      let β : {c : NNReal // 0<c} := ⟨(⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price target,
        (⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price_pos target⟩
      let paths : Set (TimePartition T) := TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg
      let score : paths → NNReal := planeNVBPhysicalRetainedPathScore P.time F.val j p x hxF f hf C state Cg β
      let ηF : ℝ := F.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr F) p x hxF f hf
      ηF≤(target.val : ℝ)/K.val →
      ∀ (Q : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr),Q.val.UsesMassProjectorStabilityInternal p Cs →
      let hxQ : x∈planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩) := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Q.property.1 p hx
      Q.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr Q) p x hxQ f hf≤(target.val : ℝ)/K.val →
      (Q.val.prismCount : ℝ)≤(budget.val : ℝ)/K.val →
      (∃ path : paths,∀ other : paths,score path≤score other) ∧
      ∀ path : paths,(∀ other : paths,score path≤score other) →
      score path≤target.val^2 ∧
      let node := fun i : Fin path.val.slabCount => (⟨(path.val.cut i.castSucc,path.val.cut i.succ),
        state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩ : {q : ℝ × ℝ // q∈C.val})
      let core := fun i => ((state.retainedMemoryOption (node i)).get
        (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))).mesh
      let U := planeNVBRetainedPathRealization state Cg path
      U.UsesMassProjectorStabilityInternal p Cs →
      (∀ i,(core i).localMassProjectorStableInternal p Cs.val) →
      (∀ i,((core (overlayPrevIndex i)).overlay (core i)).localMassProjectorStableInternal p Cs.val) →
      (∀ i,((core i).overlay (core (overlayNextIndex i))).localMassProjectorStableInternal p Cs.val) →
      ∃ V : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr,V.val=U ∧
        V.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr V) p x
          (PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) V.property.1 p hx) f hf ≤
            (target.val : ℝ) ∧ V.val.prismCount≤6*budget.val := by
  intro reliable best T gStar
  let k : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
  obtain ⟨D₀,realize⟩ := planeNVBCited_retainedMeasuredEstimator_internal a p j Cs Cg Cr hve sz reliable best
  let D : {c : ℝ // 1≤c} := ⟨max 1 D₀.val,le_max_left _ _⟩
  have hD : 0<D.val := zero_lt_one.trans_le D.property
  obtain ⟨K,hK,force⟩ := planeNVBCited_affordable_minimizer_internal uniformPatchBound p k reliable T gStar Cg D
  refine ⟨K,?_⟩
  intro P base F
  obtain ⟨R,hR,realizeR⟩ := realize P gStar base F
  refine ⟨R,hR,?_⟩
  intro sF sR x hx f hf C target budget start state hxF floor w initialBudget pending init hist done β paths score ηF
    smallF Q sQ hxQ smallQ sizeQ
  obtain ⟨_,_,minExists,bound⟩ := force Cs P Cr F Q sF sQ x hxF hxQ f hf C.property target initialBudget budget
    start state pending init hist done smallF smallQ sizeQ
  refine ⟨minExists,?_⟩
  intro path minPath
  let τ : ℝ := target.val
  have hτ : 0≤τ := NNReal.coe_nonneg _
  have smallScore : (score path : ℝ)≤(τ/(2*D.val))^2 := bound path minPath
  have half : 0≤τ/(2*D.val) := div_nonneg hτ (mul_nonneg (by norm_num) hD.le)
  have frac : τ/(2*D.val)≤τ := (div_le_iff₀ (mul_pos (by norm_num) hD)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left D.property hτ,hτ])
  have scoreTest : score path≤target.val^2 := by
    exact_mod_cast (smallScore.trans (pow_le_pow_left₀ half frac 2))
  refine ⟨scoreTest,?_⟩
  intro node core U sU sc sl sr
  obtain ⟨V,hV,hmeasured⟩ := realizeR sF sR x hx f hf C target budget start state init hist path sU sc sl sr
  refine ⟨V,hV,?_,?_⟩
  · have fpos : 0≤ηF := F.val.measuredEstimator_nonneg_internal P.time j _ p x hxF f hf
    have rootbound : Real.sqrt (score path : ℝ)≤τ/(2*D.val) := Real.sqrt_le_iff.mpr ⟨half,smallScore⟩
    calc
      _ ≤ D₀.val*(ηF+Real.sqrt (score path : ℝ)) := hmeasured
      _ ≤ D.val*(ηF+Real.sqrt (score path : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg fpos (Real.sqrt_nonneg _))
      _ ≤ D.val*(τ/K.val+τ/(2*D.val)) := mul_le_mul_of_nonneg_left (add_le_add smallF rootbound) hD.le
      _ = τ*(D.val/K.val)+τ/2 := by field_simp
      _ ≤ τ*(1/2)+τ/2 := add_le_add (mul_le_mul_of_nonneg_left hK hτ) le_rfl
      _ = τ := by ring
  · rw [hV]
    exact planeNVBRetainedPath_physicalCount_of_score_test_internal uniformPatchBound P.time F.val j p x hxF f hf C
      gStar Cg Cr target initialBudget budget start state init hist path scoreTest

end SpaceTimeOptimality.Optimality

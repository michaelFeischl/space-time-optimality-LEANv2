module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellDroppedMassInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCatalogTruncatedPriceBridgeInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalRetainedPathScore
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredEstimatorInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingRefinementInternal

/-! Full physical spatial price on actual retained catalog paths, with the
literal stored error and the original fine estimator. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Every actual retained tiling and its literal Option.get memory meshes
satisfy the component dropped-price bound and the full-score bound. This
stronger statement in particular applies to all initialized continuations;
it does not assert reachability of arbitrary catalog states. -/
theorem planeNVBRetainedPath_fullSpatialPrice_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P : TimePartition T) (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (F.spatial ⟨0,F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P f)
    (C : {C : Finset (ℝ × ℝ) //
      TimePartition.IsTimeForestCatalog ⟨j+2,Nat.le_add_left 2 j⟩ P F.time C})
    (state : PlaneNVBCappedSearchCatalogState a C.val)
    (Cg : {c : ℝ // 1 ≤ c}) (β : {b : NNReal // 0 < b})
    (path : TimePartition.retainedTilings (tEnd := T) state.retainedIntervalsInternal Cg) :
    let hPF : P.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ F.time := by
      have go {Q : TimePartition T} {D : Finset (ℝ × ℝ)}
          (h : TimePartition.IsTimeForestCatalog ⟨j+2,Nat.le_add_left 2 j⟩ P Q D) :
          P.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q := by
        induction h with
        | initial => exact Relation.ReflTransGen.refl
        | step _ hs ih => exact Relation.ReflTransGen.tail ih hs
      exact go C.property
    let node (i : Fin path.val.slabCount) : {q : ℝ × ℝ // q ∈ C.val} :=
      ⟨(path.val.cut i.castSucc,path.val.cut i.succ),
        state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩
    let memory (i : Fin path.val.slabCount) :=
      (state.retainedMemoryOption (node i)).get
        (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))
    let full : ℝ := ∑ i : Fin path.val.slabCount,
      (planeNVBSearchCellForestPriceInternal F.time F.spatial j p x hx f
        path.val i (memory i).mesh : ℝ)
    let stored : ℝ := ∑ i : Fin path.val.slabCount,
      ((memory i).leafSum
        (planeNVBCatalogSearchCellTruncatedPriceInternal P F.time F.spatial j p x hx f C (node i)) : ℝ)
    let spatialSq : ℝ := ∑ i : Fin F.time.slabCount,
      ∑ n : Fin (F.spatial i).val.leafNodes.length,
        (planeNVBSpatialIndicatorSqInternal F.time F.spatial j p x hx f i n : ℝ)
    0 ≤ full-stored ∧
    full ≤ stored+spatialSq ∧
    full ≤ (planeNVBPhysicalRetainedPathScore P F j p x hx f hf C state Cg β path : ℝ) +
      (F.measuredEstimatorInternal P j hPF p x hx f hf)^2 := by
  classical
  intro hPF node memory full stored spatialSq
  have hparent : ∀ q : Fin F.time.slabCount,
      ∃ s : Fin path.val.slabCount, F.time.slab q ⊆ path.val.slab s := by
    intro q
    obtain ⟨t, ht⟩ := F.time.slab_nonempty q
    have htT : t ∈ Ioc 0 T.val := by
      rw [← F.time.iUnion_slab_eq_Ioc]
      exact mem_iUnion.mpr ⟨q, ht⟩
    rw [← path.val.iUnion_slab_eq_Ioc] at htT
    obtain ⟨s, hs⟩ := mem_iUnion.mp htT
    rcases C.property.final_leaf_compatible (node s).val (node s).property q with h | h
    · exact ⟨s, h⟩
    · exact False.elim (h.le_bot ⟨ht, hs⟩)
  choose parent hp using hparent
  have hmemory (i : Fin path.val.slabCount) :
      (memory i).leafSum
          (planeNVBCatalogSearchCellTruncatedPriceInternal P F.time F.spatial j p x hx f C (node i)) =
        planeNVBSearchCellTruncatedForestPriceInternal F.time F.spatial j p x hx f
          path.val i (memory i).mesh := by
    unfold PlaneNVBCappedSearchMemory.leafSum planeNVBSearchCellTruncatedForestPriceInternal
    apply Finset.sum_congr rfl
    intro n _
    exact planeNVBCatalogSearchCellTruncatedPrice_eq_of_endpoints_internal
      P F.time F.spatial j p x hx f C (node i) _ path.val i rfl
  have hstored : stored = ∑ i : Fin path.val.slabCount,
      (planeNVBSearchCellTruncatedForestPriceInternal F.time F.spatial j p x hx f
        path.val i (memory i).mesh : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z : NNReal => (z : ℝ)) (hmemory i)
  have hd := planeNVBSearchCell_dropped_mass_internal F.time F.spatial j p x hx f
    path.val (fun i => (memory i).mesh) parent hp
  dsimp only at hd
  rw [Finset.sum_sub_distrib, ← hstored] at hd
  have hcomponent : full ≤ stored + spatialSq := by
    exact (sub_le_iff_le_add.mp hd.2).trans_eq (add_comm spatialSq stored)
  have hscore : stored ≤
      (planeNVBPhysicalRetainedPathScore P F j p x hx f hf C state Cg β path : ℝ) := by
    have hnn : (∑ i : Fin path.val.slabCount, (memory i).leafSum
        (planeNVBCatalogSearchCellTruncatedPriceInternal P F.time F.spatial j p x hx f C (node i))) ≤
        planeNVBPhysicalRetainedPathScore P F j p x hx f hf C state Cg β path := by
      calc
        _ ≤ ∑ i : Fin path.val.slabCount, ((memory i).leafSum
            (planeNVBCatalogSearchCellTruncatedPriceInternal P F.time F.spatial j p x hx f C (node i)) +
            β.val * ((memory i).cost : NNReal)) :=
          Finset.sum_le_sum fun i _ => le_add_of_nonneg_right zero_le
        _ ≤ _ := by
          unfold planeNVBPhysicalRetainedPathScore
          exact le_add_of_nonneg_left zero_le
    dsimp only [stored]
    exact_mod_cast hnn
  have hspatial : spatialSq ≤ (F.measuredEstimatorInternal P j hPF p x hx f hf)^2 := by
    rw [F.measuredEstimator_sq_internal P j hPF p x hx f hf]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _)
  exact ⟨hd.1, hcomponent, hcomponent.trans (add_le_add hscore hspatial)⟩

end SpaceTimeOptimality.Optimality

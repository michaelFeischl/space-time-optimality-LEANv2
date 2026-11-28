module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkedPrismAreaInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredEstimatorInternal

/-! A positive planar measured estimator and any legal source marking give
a proper admissible refinement of the actual physical mesh. -/

public section

open Set TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

private theorem no_old_child {T : {t : ℝ // 0<t}} (P : TimePartition T) (k : {d : ℕ // 2≤d})
    (i v : Fin P.slabCount) (b : Fin (temporalSubdivisionCount k)) : P.slab v≠P.equalChildSlab i k b := by
  intro eq
  have sub : P.slab v⊆P.slab i := eq ▸ P.equalChildSlab_subset_parent k i b
  have vi : v=i := by
    by_contra ne
    obtain ⟨t,ht⟩ := P.slab_nonempty v
    exact (P.slabs_disjoint _ _ ne).le_bot ⟨ht,sub ht⟩
  subst v
  have e := (Ioc_eq_Ioc_iff (Or.inl (P.cut_strictMono i.castSucc_lt_succ))).mp eq
  have len : P.slabLength i=P.slabLength i/(temporalSubdivisionCount k : ℝ) := by
    conv_lhs => unfold TimePartition.slabLength; rw [e.1,e.2]
    exact P.equalChildCut_succ_sub i k b
  have hm : (1:ℝ)<temporalSubdivisionCount k := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) (le_max_left 2 (6-k.val)))
  exact (div_lt_self (P.slabLength_pos i) hm).ne' len

theorem positiveMeasured_markedRefinement_internal {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (I₀ : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ P.time) (p : {s : ℕ // 1≤s})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (grade : P.time.IsForwardGraded Cg)
    (θ : ℝ) (hθ : 0<θ) (pos : 0<P.measuredEstimatorInternal I₀ j hI p x hx f hf) (S : Finset P.BulkTagInternal)
    (bulk : P.IsBulkMarkingInternal (fun t => (P.measuredLocalSqInternal I₀ j hI p x hx f hf t).val) θ S) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let marks := P.time.closedTimeMarksInternal k Cg (Finset.univ.filter fun i => Sum.inl i∈S)
    ∃ Q, Q≠P ∧ Relation.ReflTransGen (RefinementStepInternal k) P Q ∧ Q.IsAdmissibleInternal Cg Cr ∧
      (∀ i∈marks,∀ b : Fin (temporalSubdivisionCount k),∃ q,Q.time.slab q=P.time.equalChildSlab i k b) ∧
      (∀ i∉marks,∃ q,Q.time.slab q=P.time.slab i) ∧
      ∀ q,∃ i,Q.time.slab q⊆P.time.slab i ∧
        ∀ z∈P.markedSpatialRequestsInternal S i,PlaneNVBTree.isInternalAt ((Q.spatial q).val.refinement z.root) z.path := by
  intro k marks
  obtain ⟨Q,reach,adm,child,same,realizes⟩ := P.exists_nestedRealization_internal k Cg Cr grade S
  refine ⟨Q,?_,reach,adm,child,same,realizes⟩
  intro eq
  subst Q
  have hp := Real.sqrt_pos.mp pos
  obtain ⟨t,mem,_⟩ := P.bulk_nonempty_internal hθ hp bulk
  cases t with
  | inl i =>
    have mark := (P.time.closedTimeMarksInternal_spec k Cg (Finset.univ.filter fun i => Sum.inl i∈S)).1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩)
    let b : Fin (temporalSubdivisionCount k) := ⟨0,temporalSubdivisionCount_pos k⟩
    obtain ⟨v,hv⟩ := child i mark b
    exact no_old_child P.time k i v b hv
  | inr b =>
    have e := (P.markedPrism_areas_le_half_internal P k S reach realizes b b mem ⟨Subset.rfl,Subset.rfl⟩).1
    have h : 0<volume.real (P.prismCellInternal b) := (a.nodeTriangle ((P.spatial b.1).val.leafNodes.get b.2)).area_pos_internal
    linarith only [e,h]

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

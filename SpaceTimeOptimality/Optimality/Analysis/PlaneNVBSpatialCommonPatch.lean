module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialCommonCell
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialRefinementWeights

/-! Two-sided spatial stability on common planar prisms in the Radau companion paper, Theorem 4.4. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "Mesh" T => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

private theorem prism_energy {T : {t : ℝ // 0<t}} (U : Mesh T)
    (p : {d : ℕ // 1≤d}) (k : {d : ℕ // 2≤d}) (q : U.PrismTagInternal)
    (B : planeNVBSlabFETrialInternal U.time U.spatial p k q.1)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let h := (a.nodeTriangle (U.activePrismNode q)).estimatorSizeInternal
    let H := (a.nodeTriangle (U.outgoingPrismNode q)).estimatorSizeInternal
    (planeNVBFEPrismSpatialIndicatorSqInternal U.time U.spatial p k q.1 B f q.2).val =
      U.time.weightedEndpointEnergyInternal q.1 k.val (h^2) (H^2)
        (planeNVBFECellResidualTimeInternal U.time (U.spatial q.1) p B.val f q.1 q.2) +
      ∑ l : Fin 3,∑ s : (U.spatial q.1).facetNeighborsInternal q.2 l,
        U.time.weightedEndpointEnergyInternal q.1 k.val h H
          (planeNVBFEFacetJumpTimeInternal U.time (U.spatial q.1) p B.val q.1 ⟨q.2,l,s⟩) :=
  planeNVBFEPrismSpatialIndicatorSq_eq_internal U.time U.spatial p k q.1 B f q.2

/-- The full indicator of a fixed trial agrees on an unchanged prism with
unchanged outgoing triangle. Refinement elsewhere can change its neighbors. -/
theorem PlaneNVBSpaceTimeMeshV2.fixedField_commonPrism
    {T : {t : ℝ // 0<t}} (P Q : Mesh T)
    (p : {d : ℕ // 1≤d}) (k : {d : ℕ // 2≤d})
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (trial : P.trialStageInternal p k) (copy : Q.trialStageInternal p k)
    (same : (Q.trialStageAmbientInternal p k copy).2=(P.trialStageAmbientInternal p k trial).2)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (b : P.PrismTagInternal) (q : Q.PrismTagInternal)
    (time : Q.time.slab q.1=P.time.slab b.1) (active : Q.activePrismNode q=P.activePrismNode b)
    (outgoing : Q.outgoingPrismNode q=P.outgoingPrismNode b) :
    (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k q.1
      (Q.trialStage_existsUnique_slabTrial_internal p k copy q.1).choose f q.2).val =
    (planeNVBFEPrismSpatialIndicatorSqInternal P.time P.spatial p k b.1
      (P.trialStage_existsUnique_slabTrial_internal p k trial b.1).choose f b.2).val := by
  let history := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp
    (spatialRefinement_of_slab_subset reach time.subset)
  let length (z : PlaneNVBNode r) := (a.nodeTriangle z).estimatorSizeInternal
  let B := (P.trialStage_existsUnique_slabTrial_internal p k trial b.1).choose
  let W := (Q.trialStage_existsUnique_slabTrial_internal p k copy q.1).choose
  have weighted := PlaneNVBMeshV2.commonCell_fixed_weighted P.time Q.time b.1 q.1 time
    (P.spatial b.1) (Q.spatial q.1) history b.2 q.2 active p k.val
    (length (P.activePrismNode b)) (length (P.outgoingPrismNode b)) B.val f
  have lift := P.refinedTrial_slabLift Q p k trial copy same b.1 q.1 time.subset history
  rw [prism_energy Q p k q W f,prism_energy P p k b B f]
  dsimp only
  rw [active,outgoing,lift]
  exact congrArg₂ (·+·) weighted.1 (Finset.sum_congr rfl (fun d _ => weighted.2 d))

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
private theorem leaf_eq_of_common_cell
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (ref : Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep M N)
    (m : Fin M.val.leafNodes.length) (n : Fin N.val.leafNodes.length)
    (eq : (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior =
      (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior) :
    N.val.leafNodes.get n=M.val.leafNodes.get m := by
  let z := N.val.leafNodes.get n
  let b := M.val.leafNodes.get m
  obtain ⟨c,hc,root,⟨t,path⟩,sub,_⟩ := M.refined_leaf_area_internal N ref z (List.get_mem _ n)
  obtain ⟨d,rfl⟩ := List.mem_iff_get.mp hc
  obtain rfl : d=m := M.cell_containers_eq_internal _ (N.cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ n)).1
    d m sub eq.subset
  have node : a.nodeTriangle z=(a.nodeTriangle b).descendant t := by
    change (a.val z.root).descendant z.path=_
    rw [← root,← path]
    exact List.foldl_append
  have area := congrArg (fun s : Set NVBPlane => volume.real s) eq
  change volume.real (a.nodeTriangle z).triangle.closedInterior = volume.real (a.nodeTriangle b).triangle.closedInterior at area
  rw [node,TwoDimNVBTriangle.area_descendant_internal] at area
  have nil : t=[] := by
    by_contra ht
    have gt : 1 < (2:ℝ)^t.length := one_lt_pow₀ (by norm_num) (List.length_pos_iff.mpr ht).ne'
    exact (div_lt_self (a.nodeTriangle b).area_pos_internal gt).ne area
  rw [nil,List.append_nil] at path
  exact congrArg₂ PlaneNVBNode.mk root.symm path.symm

/-- On any patch of common prisms with unchanged outgoing triangles, the
absolute estimator difference is bounded by the graph error between the
two selected solutions. A common prism is indexed once in each mesh. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem planeNVB_common_spatial_patch_stability_of_shapeBound
    (p : {d : ℕ // 1≤d}) (j : ℕ) (Cr : {c : ℝ // 0<c}) (σ : ℝ) (hσ : 1≤σ) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}} (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
      (Cg : {c : ℝ // 1≤c}), Q.IsAdmissibleInternal Cg Cr →
      ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (S : Finset P.PrismTagInternal) (fine : S → Q.PrismTagInternal),
      (∀ b, Q.time.slab (fine b).1=P.time.slab b.val.1 ∧
        Q.prismCellInternal (fine b)=P.prismCellInternal b.val ∧
        (a.nodeTriangle (Q.outgoingPrismNode (fine b))).triangle.closedInterior=
          (a.nodeTriangle (P.outgoingPrismNode b.val)).triangle.closedInterior) →
      let hxQ := P.first_fe_of_reachable_internal k reach p hx
      |Real.sqrt (∑ b : S, (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hxQ f
          (fine b).1 (fine b).2).val) -
        Real.sqrt (∑ b ∈ S, (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val)| ≤
        C * ‖planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hxQ f -
          planeNVBSelectedGraphPointInternal P.time P.spatial j p x hx f‖ := by
  classical
  intro k
  obtain ⟨C,hC,perturb⟩ := planeNVB_selected_spatial_patch_perturbation_of_shapeBound p j Cr σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a bounded shape T P Q reach Cg adm x hx f S fine common hxQ
  obtain ⟨copy,copyEq,patch⟩ := perturb a shape P Q reach Cg adm x hx f
  let trial := (P.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
  have same := copyEq.trans (P.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1.2.symm
  have owner (b : S) : P.prismParentInternal Q reach (fine b)=b.val := by
    apply (P.prismParent_iff_internal Q reach _ _).2
    refine ⟨(common b).1.subset,?_⟩
    exact (common b).2.1.subset
  let emb : S ↪ Q.PrismTagInternal := ⟨fine, fun u v h => Subtype.ext ((owner u).symm.trans
    ((congrArg (P.prismParentInternal Q reach) h).trans (owner v)))⟩
  have fixed (b : S) :
      (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k (fine b).1
        (Q.trialStage_existsUnique_slabTrial_internal p k copy (fine b).1).choose f (fine b).2).val =
      (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.val.1 b.val.2).val := by
    have active := leaf_eq_of_common_cell _ _
      (PlaneNVBSpaceTimeMeshV2.spatialRefinement_of_slab_subset reach (common b).1.subset)
      b.val.2 (fine b).2 (common b).2.1
    have outgoing := leaf_eq_of_common_cell _ _
      (P.reduced_refinement_of_time_parent_internal Q reach _ _ (common b).1.subset)
      (planeNVBReducedCellIndexInternal P.time P.spatial b.val.1 b.val.2)
      (planeNVBReducedCellIndexInternal Q.time Q.spatial (fine b).1 (fine b).2) (common b).2.2
    rw [P.fixedField_commonPrism Q p k reach trial copy same f b.val (fine b)
      (common b).1 active outgoing,P.selectedFullTrial_slabLift_eq_internal p j x hx f b.val.1,
      planeNVBFEPrismSpatialIndicatorSq_selected_internal]
  have h := patch (Finset.univ.map emb)
  rw [Finset.sum_map,Finset.sum_map] at h
  have pooled : (∑ b : S,
      (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k (emb b).1
        (Q.trialStage_existsUnique_slabTrial_internal p k copy (emb b).1).choose f (emb b).2).val) =
      ∑ b ∈ S,(planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val :=
    (Finset.sum_congr rfl (fun b _ => fixed b)).trans (Finset.sum_coe_sort S (fun b : P.PrismTagInternal =>
      (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val))
  rw [← pooled]
  exact h

/-- On any patch of common prisms with unchanged outgoing triangles, the
absolute estimator difference is bounded by the graph error between the
two selected solutions. A common prism is indexed once in each mesh. -/
theorem planeNVB_common_spatial_patch_stability
    (p : {d : ℕ // 1≤d}) (j : ℕ) (Cr : {c : ℝ // 0<c}) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (P Q : Mesh T)
      (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
      (Cg : {c : ℝ // 1≤c}), Q.IsAdmissibleInternal Cg Cr →
      ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (S : Finset P.PrismTagInternal) (fine : S → Q.PrismTagInternal),
      (∀ b, Q.time.slab (fine b).1=P.time.slab b.val.1 ∧
        Q.prismCellInternal (fine b)=P.prismCellInternal b.val ∧
        (a.nodeTriangle (Q.outgoingPrismNode (fine b))).triangle.closedInterior=
          (a.nodeTriangle (P.outgoingPrismNode b.val)).triangle.closedInterior) →
      let hxQ := P.first_fe_of_reachable_internal k reach p hx
      |Real.sqrt (∑ b : S, (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hxQ f
          (fine b).1 (fine b).2).val) -
        Real.sqrt (∑ b ∈ S, (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val)| ≤
        C * ‖planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hxQ f -
          planeNVBSelectedGraphPointInternal P.time P.spatial j p x hx f‖ := by
  let geometry := a.exists_shapeBound
  let bound := planeNVB_common_spatial_patch_stability_of_shapeBound p j Cr geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality

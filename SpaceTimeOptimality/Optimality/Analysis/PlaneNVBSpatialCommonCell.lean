module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialRefinementResidual
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialPatchPerturbation
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetInteriorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismSpatialIndicatorInternal

/-! Equality of the fixed-field spatial indicator on common prisms in the Radau companion paper, Theorem 4.4. -/

public section
open Set MeasureTheory TopologicalSpace
open scoped MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem restrict_same_weighted {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {K F : Set X} (setEq : F=K) {a b c d : ℝ} (leftEq : c=a) (rightEq : d=b)
    (hab : a<b) (hcd : c<d) (ends₁ : a≤c) (ends₂ : d≤b) (inc : F ⊆ K)
    (k : ℕ) (low high : ℝ) (g : Lp (Lp ℝ 2 (μ.restrict K)) 2 (volume.restrict (Ioc a b))) :
    let D := planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set μ inc) ℝ
    let fine := D.compLp (heatIocL2RestrictionInternal ends₁ ends₂ g)
    low*‖fine‖^2+(high-low)*‖heatEndpointComplementProjection _ c d hcd k fine‖^2 =
      low*‖g‖^2+(high-low)*‖heatEndpointComplementProjection _ a b hab k g‖^2 := by
  subst F c d
  intro D fine
  have self (v : Lp ℝ 2 (μ.restrict K)) : D v = v :=
    Lp.ext (planeNVBSearchCellRestrictLp_ae_internal _ _)
  have time : heatIocL2RestrictionInternal ends₁ ends₂ g = g :=
    Lp.ext (heatIocL2RestrictionInternal_ae ends₁ ends₂ g)
  have h : fine = g := by
    dsimp only [fine]
    rw [time]
    apply Lp.ext
    filter_upwards [D.coeFn_compLp g] with t ht
    exact ht.trans (self _)
  rw [h]

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

/-- The fine trial representing a fixed coarse field has precisely the
coefficientwise spatial inclusion of the coarse polynomial on every fine slab. -/
theorem PlaneNVBSpaceTimeMeshV2.refinedTrial_slabLift
    (Q U : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (P : Q.trialStageInternal p k) (R : U.trialStageInternal p k)
    (same : (U.trialStageAmbientInternal p k R).2=(Q.trialStageAmbientInternal p k P).2)
    (i : Fin Q.time.slabCount) (j : Fin U.time.slabCount) (sub : U.time.slab j ⊆ Q.time.slab i)
    (history : ∀ z : PlaneNVBNode r, PlaneNVBTree.isInternalAt ((Q.spatial i).val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt ((U.spatial j).val.refinement z.root) z.path) :
    (U.trialStage_existsUnique_slabTrial_internal p k R j).choose.val =
      PolynomialModule.map ℝ ((Q.spatial i).coreFEInclusion_internal (U.spatial j) history p)
        (Q.trialStage_existsUnique_slabTrial_internal p k P i).choose.val := by
  have onFine := U.trialStageAmbient_value_slab_internal p k R j
  have onCoarse := (Q.trialStageAmbient_value_slab_internal p k P i).filter_mono
    (ae_mono (Measure.restrict_mono_set volume sub))
  rw [same] at onFine
  have poly : R.val j = P.val i :=
    heatPolynomialModule_eq_of_ae_eqOn_Ioc_internal _ _ _ _ (U.time.cut_strictMono j.castSucc_lt_succ)
      (onFine.symm.trans onCoarse)
  have lifted := (U.trialStage_existsUnique_slabTrial_internal p k R j).choose_spec.1.trans
    (poly.trans (Q.trialStage_existsUnique_slabTrial_internal p k P i).choose_spec.1.symm)
  apply PolynomialModule.coeff_injective
  ext l
  exact congrArg (fun z : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) => z.coeff l) lifted

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- A common active triangle has exactly the same interior faces before and
after refinement. The mesh on the other side of a face may have changed. -/
theorem PlaneNVBMeshV2.commonCell_facetEquiv (M N : Mesh)
    (m : Fin M.val.leafNodes.length) (n : Fin N.val.leafNodes.length)
    (same : N.val.leafNodes.get n = M.val.leafNodes.get m) (d : Fin 3) :
    Nonempty (N.facetNeighborsInternal n d ≃ M.facetNeighborsInternal m d) := by
  classical
  apply Fintype.card_eq.mp
  rw [Fintype.card_coe,Fintype.card_coe,N.facetNeighbors_card_internal,M.facetNeighbors_card_internal,same]

/-- The cell and directed-facet contributions agree separately on a common
slab and common active cell. All endpoint projections and both weights are
preserved, including when the neighboring active triangulation changes. -/
theorem PlaneNVBMeshV2.commonCell_fixed_weighted
    (P Q : TimePartition T) (i : Fin P.slabCount) (j : Fin Q.slabCount)
    (slabEq : Q.slab j = P.slab i)
    (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (m : Fin M.val.leafNodes.length) (n : Fin N.val.leafNodes.length)
    (same : N.val.leafNodes.get n = M.val.leafNodes.get m)
    (p : {q : ℕ // 1≤q}) (k : ℕ) (h H : ℝ)
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let BN := PolynomialModule.map ℝ (M.coreFEInclusion_internal N history p) B
    Q.weightedEndpointEnergyInternal j k (h^2) (H^2) (planeNVBFECellResidualTimeInternal Q N p BN f j n) =
      P.weightedEndpointEnergyInternal i k (h^2) (H^2) (planeNVBFECellResidualTimeInternal P M p B f i m) ∧
    ∀ d : Fin 3,
      (∑ s : N.facetNeighborsInternal n d, Q.weightedEndpointEnergyInternal j k h H
        (planeNVBFEFacetJumpTimeInternal Q N p BN j ⟨n,d,s⟩)) =
      ∑ s : M.facetNeighborsInternal m d, P.weightedEndpointEnergyInternal i k h H
        (planeNVBFEFacetJumpTimeInternal P M p B i ⟨m,d,s⟩) := by
  classical
  intro BN
  have ends := (Ioc_subset_Ioc_iff (Q.cut_strictMono j.castSucc_lt_succ)).mp slabEq.subset
  have back := (Ioc_subset_Ioc_iff (P.cut_strictMono i.castSucc_lt_succ)).mp slabEq.symm.subset
  have leftEq := le_antisymm back.2 ends.2
  have rightEq := le_antisymm ends.1 back.1
  have owner : M.fineCell_coarseParentInternal N history n = m :=
    (M.fineCell_coarseParent_existsUnique_internal N history n).unique
      (M.fineCell_coarseParent_contains_internal N history n) (by rw [same])
  constructor
  · rw [M.fixedResidual_restrict P Q i j slabEq.subset N history p B f n m owner]
    have cellEq := congrArg (fun z => (a.nodeTriangle z).triangle.closedInterior) same
    exact restrict_same_weighted volume cellEq leftEq rightEq (P.cut_strictMono i.castSucc_lt_succ)
      (Q.cut_strictMono j.castSucc_lt_succ) ends.2 ends.1 cellEq.subset k (h^2) (H^2) _
  intro d
  let eqv := (M.commonCell_facetEquiv N m n same d).some
  apply Fintype.sum_equiv eqv
  intro s
  have across : M.fineCell_coarseParentInternal N history n ≠
      M.fineCell_coarseParentInternal N history s.val.1 := by
    intro coincide
    have contains := M.fineCell_coarseParent_contains_internal N history s.val.1
    rw [← coincide,owner,← same] at contains
    have equal := (N.fineCell_coarseParent_existsUnique_internal N (fun _ => id) s.val.1).unique
      (y₁:=s.val.1) (y₂:=n) Subset.rfl contains
    exact (Finset.mem_filter.mp s.property).2.1 (congrArg N.val.leafNodes.get equal.symm)
  have face := congrArg (fun z => ((a.nodeTriangle z).triangle.faceOpposite d).closedInterior) same
  rw [M.fixedJump_restrict P Q i j slabEq.subset N history p B ⟨n,d,s⟩ m owner across d (eqv s) face.subset]
  exact restrict_same_weighted (μH[1]) face leftEq rightEq (P.cut_strictMono i.castSucc_lt_succ)
    (Q.cut_strictMono j.castSucc_lt_succ) ends.2 ends.1 face.subset k h H _

end SpaceTimeOptimality.Optimality

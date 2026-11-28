module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialRefinementResidual
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismSpatialIndicator

/-! Assembly of the fixed coarse cell residual and all directed flux jumps
on planar descendants, with the original load and actual outgoing mesh. -/

public section
open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

private theorem regroup_fine_facets (M N : Mesh)
    (history : ∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (m : Fin M.val.leafNodes.length) (f : N.directedFacetIndexInternal → ℝ)
    (zero : ∀ e : N.directedFacetIndexInternal,M.fineCell_coarseParentInternal N history e.1 =
      M.fineCell_coarseParentInternal N history e.2.2.val.1 → f e=0) :
    let owner := M.fineCell_coarseParentInternal N history
    (∑ n ∈ Finset.univ.filter (fun n => owner n=m), ∑ s : Fin 3,
        ∑ t : N.facetNeighborsInternal n s,f ⟨n,s,t⟩) =
      ∑ d : Fin 3,∑ _ : M.facetNeighborsInternal m d,
        ∑ z : M.coreBoundaryFacetFiberInternal N history m d,f z.val.val := by
  classical
  intro owner
  let D := M.coreBoundaryDirectedFacetIndexInternal N history m
  have restrict : (∑ e : N.directedFacetIndexInternal, if owner e.1=m then f e else 0) =
      ∑ e : D,f e.val := by
    let pred := fun e : N.directedFacetIndexInternal => owner e.1=m ∧ owner e.2.2.val.1≠m
    calc
      _ = ∑ e ∈ Finset.univ.filter pred, f e := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : owner e.1=m
        · by_cases h' : owner e.2.2.val.1=m
          · simp [h,h',zero e (h.trans h'.symm)]
          · simp [h,h']
        · simp [h]
      _ = _ := Finset.sum_subtype (p := pred) _ (by simp) f
  have group : (∑ e : D,f e.val) =
      ∑ d : Fin 3,∑ z : M.coreBoundaryFacetFiberInternal N history m d, f z.val.val :=
    (Fintype.sum_fiberwise (M.coreBoundaryFacetChoiceInternal N history m) (fun z => f z.val)).symm
  have incident (d : Fin 3) (z : M.coreBoundaryFacetFiberInternal N history m d) :
      Nonempty (M.facetNeighborsInternal m d) := by
    let fine := z.val.val
    have left : owner fine.1=m := z.val.property.1
    have ne : owner fine.1 ≠ owner fine.2.2.val.1 := fun h => z.val.property.2 (h.symm.trans left)
    obtain ⟨d',s,k,hf,_⟩ := ((M.fineFacet_sameParent_or_coarseFacet_internal N history
      fine.1 fine.2.1 fine.2.2).resolve_left ne).2
    have inFace := M.coreBoundaryFacetChoice_contains_internal N history m z.val
    rw [z.property] at inFace
    change ((a.nodeTriangle (N.val.leafNodes.get fine.1)).triangle.faceOpposite fine.2.1).closedInterior ⊆
      ((a.nodeTriangle (M.val.leafNodes.get (owner fine.1))).triangle.faceOpposite d').closedInterior at hf
    rw [left] at hf
    have he : d'=d := (M.coreBoundaryFacet_existsUnique_internal N history m z.val).unique hf inFace
    subst d'
    change (owner fine.2.2.val.1,s) ∈ M.facetNeighborsInternal (owner fine.1) d at k
    rw [left] at k
    exact ⟨⟨_,k⟩⟩
  calc
    _ = ∑ e : N.directedFacetIndexInternal, if owner e.1=m then f e else 0 := by
      rw [N.directedFacet_sum_eq_nested_internal (fun e => if owner e.1=m then f e else 0),Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : owner n=m <;> simp [h]
    _ = ∑ e : D,f e.val := restrict
    _ = _ := group.trans (by
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : Nonempty (M.facetNeighborsInternal m d)
      · have pos := Fintype.card_pos_iff.mpr h
        have card := M.facetNeighbors_card_le_one_internal m d
        rw [← Fintype.card_coe] at card
        have one : Fintype.card (M.facetNeighborsInternal m d)=1 := by omega
        simp only [Finset.sum_const,Finset.card_univ,one,one_nsmul]
      · let : IsEmpty (M.facetNeighborsInternal m d) := not_nonempty_iff.mp h
        let : IsEmpty (M.coreBoundaryFacetFiberInternal N history m d) := ⟨fun z => h (incident d z)⟩
        simp)

variable [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

private theorem fixedJump_interior (I : TimePartition T) (i : Fin I.slabCount)
    (M N : Mesh) (history : ∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
      PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (p : {q : ℕ // 1≤q}) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (e : N.directedFacetIndexInternal) (same : M.fineCell_coarseParentInternal N history e.1 =
      M.fineCell_coarseParentInternal N history e.2.2.val.1) :
    let BN := PolynomialModule.map ℝ (M.coreFEInclusion_internal N history p) B
    planeNVBFEFacetJumpTimeInternal I N p BN i e=0 := by
  intro BN
  apply Lp.ext
  filter_upwards [planeNVBFEFacetJumpTime_ae_internal I N p BN i e,Lp.coeFn_zero (Lp ℝ 2 ((μH[1]).restrict
    ((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior)) 2 (volume.restrict (I.slab i))] with t ht hzero
  have eq : PolynomialModule.eval t BN=M.coreFEFineLiftInternal N p history (PolynomialModule.eval t B) :=
    (PolynomialModule.eval_map ℝ (M.coreFEInclusion_internal N history p) B t).trans (Subtype.ext rfl)
  exact ht.trans ((congrArg (N.facetFluxJumpInternal p e.1 e.2.1 e.2.2) eq).trans
    ((M.coreFEFineFacetJump_zero_of_sameParent_internal N history p _ e.1 e.2.1 e.2.2 same).trans hzero.symm))

private theorem prism_weighted (U : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {d : ℕ // 1≤d}) (k : {d : ℕ // 2≤d}) (i : Fin U.time.slabCount)
    (B : planeNVBSlabFETrialInternal U.time U.spatial p k i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (n : Fin (U.spatial i).val.leafNodes.length) :
    let m := U.activePrismNode ⟨i,n⟩
    let o := U.outgoingPrismNode ⟨i,n⟩
    let h := (a.nodeTriangle m).estimatorSizeInternal
    let H := (a.nodeTriangle o).estimatorSizeInternal
    let g := planeNVBFECellResidualTimeInternal U.time (U.spatial i) p B.val f i n
    (planeNVBFEPrismSpatialIndicatorSqInternal U.time U.spatial p k i B f n).val =
      U.time.weightedEndpointEnergyInternal i k.val (volume.real (a.nodeTriangle m).triangle.closedInterior)
        (volume.real (a.nodeTriangle o).triangle.closedInterior) g +
      ∑ d : Fin 3,∑ nb : (U.spatial i).facetNeighborsInternal n d,U.time.weightedEndpointEnergyInternal i k.val h H
        (planeNVBFEFacetJumpTimeInternal U.time (U.spatial i) p B.val i ⟨n,d,nb⟩) := by
  intro m o h H g
  have e (z : PlaneNVBNode r) : (a.nodeTriangle z).estimatorSizeInternal^2 =
      volume.real (a.nodeTriangle z).triangle.closedInterior :=
    Real.sq_sqrt (a.nodeTriangle z).area_pos_internal.le
  change h^2*‖g‖^2+(H^2-h^2)*‖U.time.endpointComplementProjection i k.val _ g‖^2+_ = _
  exact congrArg₂ (· + ·) (congrArg₂ (fun c d => c*‖g‖^2+(d-c)*‖U.time.endpointComplementProjection i k.val _ g‖^2)
    (e m) (e o)) rfl

namespace PlaneNVBSpaceTimeMeshV2

/-- Fixed-field monotonicity and strict reduction on all spatial descendants
of a single coarse prism over any selection of its fine time slabs. The
two finite-element descriptions represent exactly the same polynomial. -/
theorem fixedField_prism_refinement
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {d : ℕ // 1≤d}) (k : {d : ℕ // 2≤d})
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q) (b : P.PrismTagInternal)
    (reduce : Bool) (strict : reduce=true → P.StrictPrismDescendants Q b)
    (B : planeNVBSlabFETrialInternal P.time P.spatial p k b.1)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (S : Finset (Fin Q.time.slabCount)) (subI : ∀ j : S,Q.time.slab j.val ⊆ P.time.slab b.1)
    (W : (j : S) → planeNVBSlabFETrialInternal Q.time Q.spatial p k j.val) :
    let M := P.spatial b.1
    let history := fun j : S => (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp
      (spatialRefinement_of_slab_subset reach (subI j))
    let owner := fun j : S => M.fineCell_coarseParentInternal (Q.spatial j.val) (history j)
    (∀ j : S,(W j).val=PolynomialModule.map ℝ (M.coreFEInclusion_internal (Q.spatial j.val) (history j) p) B.val) →
    (∑ j : S,∑ n ∈ Finset.univ.filter (fun n => owner j n=b.2),
      (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k j.val (W j) f n).val) ≤
      Real.sqrt (if reduce then (1/2 : ℝ) else 1)*
      (planeNVBFEPrismSpatialIndicatorSqInternal P.time P.spatial p k b.1 B f b.2).val := by
  classical
  intro M history owner same
  let cells := fun j : S => Finset.univ.filter (fun n => owner j n=b.2)
  let BN := fun j : S => PolynomialModule.map ℝ (M.coreFEInclusion_internal (Q.spatial j.val) (history j) p) B.val
  let ρ : ℝ := if reduce then 1/2 else 1
  let θ := Real.sqrt ρ
  let area := fun n : PlaneNVBNode r => volume.real (a.nodeTriangle n).triangle.closedInterior
  let length := fun n : PlaneNVBNode r => (a.nodeTriangle n).estimatorSizeInternal
  let V := P.time.weightedEndpointEnergyInternal b.1 k.val (area (P.activePrismNode b))
    (area (P.outgoingPrismNode b)) (planeNVBFECellResidualTimeInternal P.time M p B.val f b.1 b.2)
  let J := fun (d : Fin 3) (t : M.facetNeighborsInternal b.2 d) =>
    P.time.weightedEndpointEnergyInternal b.1 k.val (length (P.activePrismNode b))
      (length (P.outgoingPrismNode b)) (planeNVBFEFacetJumpTimeInternal P.time M p B.val b.1 ⟨b.2,d,t⟩)
  let v := fun (j : S) (n : Fin (Q.spatial j.val).val.leafNodes.length) =>
    Q.time.weightedEndpointEnergyInternal j.val k.val (area (Q.activePrismNode ⟨j.val,n⟩))
      (area (Q.outgoingPrismNode ⟨j.val,n⟩)) (planeNVBFECellResidualTimeInternal Q.time (Q.spatial j.val) p (BN j) f j.val n)
  let jump := fun (j : S) (e : (Q.spatial j.val).directedFacetIndexInternal) =>
    Q.time.weightedEndpointEnergyInternal j.val k.val (length (Q.activePrismNode ⟨j.val,e.1⟩))
      (length (Q.outgoingPrismNode ⟨j.val,e.1⟩)) (planeNVBFEFacetJumpTimeInternal Q.time (Q.spatial j.val) p (BN j) j.val e)
  let leaf := fun (j : S) (n : Fin (Q.spatial j.val).val.leafNodes.length) =>
    ∑ d : Fin 3,∑ t : (Q.spatial j.val).facetNeighborsInternal n d,jump j ⟨n,d,t⟩
  let faces := fun (j : S) (d : Fin 3) =>
    ∑ z : M.coreBoundaryFacetFiberInternal (Q.spatial j.val) (history j) b.2 d,jump j z.val.val
  have inside (j : S) (n : cells j) : Q.prismCellInternal ⟨j.val,n.val⟩ ⊆ P.prismCellInternal b := by
    have h : owner j n.val=b.2 := (Finset.mem_filter.mp n.property).2
    have hf := M.fineCell_coarseParent_contains_internal (Q.spatial j.val) (history j) n.val
    change _ ⊆ (a.nodeTriangle (M.val.leafNodes.get (owner j n.val))).triangle.closedInterior at hf
    rw [h] at hf
    exact hf
  have vBound : (∑ j : S,∑ n : cells j,v j n.val) ≤ ρ*V :=
    P.descendant_volumeResidual Q k reach b reduce strict p B.val f S subI cells inside
  have faceBound (d : Fin 3) (t : M.facetNeighborsInternal b.2 d) :
      (∑ j : S,faces j d) ≤ θ*J d t :=
    P.descendant_facetJump Q k reach b reduce strict p B.val S subI d t
  have zero (j : S) (e : (Q.spatial j.val).directedFacetIndexInternal)
      (h : owner j e.1=owner j e.2.2.val.1) : jump j e=0 := by
    have hj := fixedJump_interior Q.time j.val M (Q.spatial j.val) (history j) p B.val e h
    simp only [jump,TimePartition.weightedEndpointEnergyInternal,BN,hj,map_zero,norm_zero]
    ring
  have group (j : S) : (∑ n ∈ cells j,leaf j n)=∑ d : Fin 3,∑ _ : M.facetNeighborsInternal b.2 d,faces j d :=
    regroup_fine_facets M (Q.spatial j.val) (history j) b.2 (jump j) (zero j)
  have allFaces : (∑ j : S,∑ n ∈ cells j,leaf j n) ≤ θ*(∑ d : Fin 3,∑ t,J d t) := by
    simp_rw [group]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => faceBound d t
  have split (j : S) (n) :
      (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k j.val (W j) f n).val=v j n+leaf j n := by
    have eq := prism_weighted Q p k j.val (W j) f n
    dsimp only at eq
    rw [same j] at eq
    exact eq
  have cellSum (j : S) :
      (∑ n ∈ cells j,(planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k j.val (W j) f n).val) =
       (∑ n : cells j,v j n.val) + ∑ n ∈ cells j,leaf j n := by
    simp only [split,Finset.sum_add_distrib,Finset.sum_coe_sort]
  have parent : (planeNVBFEPrismSpatialIndicatorSqInternal P.time P.spatial p k b.1 B f b.2).val = V+∑ d : Fin 3,∑ t,J d t :=
    prism_weighted P p k b.1 B f b.2
  have vPos : 0 ≤ V := by
    let h := area (P.activePrismNode b)
    let H := area (P.outgoingPrismNode b)
    have hp : 0≤h := (a.nodeTriangle (P.activePrismNode b)).area_pos_internal.le
    have order : h≤H := measureReal_mono (planeNVBReducedCell_contains_internal P.time P.spatial b.1 b.2)
      (a.nodeTriangle (P.outgoingPrismNode b)).triangle.isCompact_closedInterior.measure_ne_top
    exact add_nonneg (mul_nonneg hp (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr order) (sq_nonneg _))
  have rate : ρ≤θ := by
    exact Real.le_sqrt_self_iff.mpr (by cases reduce <;> norm_num [ρ])
  change (∑ j : S,∑ n ∈ cells j,_) ≤ θ*_
  rw [parent,mul_add]
  simp only [cellSum,Finset.sum_add_distrib]
  exact add_le_add (vBound.trans (mul_le_mul_of_nonneg_right rate vPos)) allFaces

end PlaneNVBSpaceTimeMeshV2

end SpaceTimeOptimality.Optimality

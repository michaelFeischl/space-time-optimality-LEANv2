module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetSubfaceDisjointInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetJumpTransferInternal

/-! Physical fine-directed-facet fibers over one coarse owner and face. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable instance PlaneNVBMeshV2.instFintypeCoreBoundaryDirectedFacetIndexInternal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length) :
    Fintype (M.coreBoundaryDirectedFacetIndexInternal N history m) := by
  classical
  change Fintype {e : N.directedFacetIndexInternal //
    M.fineCell_coarseParentInternal N history e.1 = m ∧
    M.fineCell_coarseParentInternal N history e.2.2.val.1 ≠ m}
  infer_instance

theorem PlaneNVBMeshV2.coreBoundaryFacet_exists_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length)
    (e : M.coreBoundaryDirectedFacetIndexInternal N history m) :
    ∃ d : Fin 3,
      ((a.nodeTriangle (N.val.leafNodes.get e.val.1)).triangle.faceOpposite e.val.2.1).closedInterior ⊆
        ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior := by
  have hdiff : M.fineCell_coarseParentInternal N history e.val.1 ≠
      M.fineCell_coarseParentInternal N history e.val.2.2.val.1 := by
    intro h
    rw [e.property.1] at h
    exact e.property.2 h.symm
  obtain ⟨d,_,_,hface,_⟩ :=
    ((M.fineFacet_sameParent_or_coarseFacet_internal N history
      e.val.1 e.val.2.1 e.val.2.2).resolve_left hdiff).2
  exact ⟨d,by simpa only [e.property.1] using hface⟩

/-- A positive-length fine face cannot lie in two distinct faces of the
same physical coarse triangle. -/
private theorem TwoDimNVBTriangle.containingFacet_unique_internal
    (t f : TwoDimNVBTriangle) (i d e : Fin 3)
    (hd : (f.triangle.faceOpposite i).closedInterior ⊆
      (t.triangle.faceOpposite d).closedInterior)
    (he : (f.triangle.faceOpposite i).closedInterior ⊆
      (t.triangle.faceOpposite e).closedInterior) : d=e := by
  by_contra hde
  let A := (f.triangle.faceOpposite i).points 0
  let B := (f.triangle.faceOpposite i).points 1
  have hA_d : t.facetBasisInternal.coord d A=0 :=
    t.facetBasis_coord_face_internal d A (hd ((f.triangle.faceOpposite i).point_mem_closedInterior 0))
  have hB_d : t.facetBasisInternal.coord d B=0 :=
    t.facetBasis_coord_face_internal d B (hd ((f.triangle.faceOpposite i).point_mem_closedInterior 1))
  have hA_e : t.facetBasisInternal.coord e A=0 :=
    t.facetBasis_coord_face_internal e A (he ((f.triangle.faceOpposite i).point_mem_closedInterior 0))
  have hB_e : t.facetBasisInternal.coord e B=0 :=
    t.facetBasis_coord_face_internal e B (he ((f.triangle.faceOpposite i).point_mem_closedInterior 1))
  have hA_sum := t.facetBasisInternal.sum_coord_apply_eq_one A
  have hB_sum := t.facetBasisInternal.sum_coord_apply_eq_one B
  simp only [Fin.sum_univ_three] at hA_sum hB_sum
  have hAB : A=B := by
    apply t.facetBasisInternal.ext_elem
    intro j
    fin_cases d <;> fin_cases e <;> fin_cases j <;> simp_all
  exact (f.triangle.faceOpposite i).independent.injective.ne (by decide) hAB

theorem PlaneNVBMeshV2.coreBoundaryFacet_existsUnique_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length)
    (e : M.coreBoundaryDirectedFacetIndexInternal N history m) :
    ∃! d : Fin 3,
      ((a.nodeTriangle (N.val.leafNodes.get e.val.1)).triangle.faceOpposite e.val.2.1).closedInterior ⊆
        ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior := by
  obtain ⟨d,hd⟩ := M.coreBoundaryFacet_exists_internal N history m e
  refine ⟨d,hd,?_⟩
  intro z hz
  exact (a.nodeTriangle (M.val.leafNodes.get m)).containingFacet_unique_internal
    (a.nodeTriangle (N.val.leafNodes.get e.val.1)) e.val.2.1 z d hz hd

noncomputable def PlaneNVBMeshV2.coreBoundaryFacetChoiceInternal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length)
    (e : M.coreBoundaryDirectedFacetIndexInternal N history m) : Fin 3 :=
  (M.coreBoundaryFacet_existsUnique_internal N history m e).choose

theorem PlaneNVBMeshV2.coreBoundaryFacetChoice_contains_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length)
    (e : M.coreBoundaryDirectedFacetIndexInternal N history m) :
    ((a.nodeTriangle (N.val.leafNodes.get e.val.1)).triangle.faceOpposite e.val.2.1).closedInterior ⊆
      ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite
        (M.coreBoundaryFacetChoiceInternal N history m e)).closedInterior :=
  (M.coreBoundaryFacet_existsUnique_internal N history m e).choose_spec.1

theorem PlaneNVBMeshV2.coreBoundaryFacetChoice_eq_iff_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length)
    (e : M.coreBoundaryDirectedFacetIndexInternal N history m) (d : Fin 3) :
    M.coreBoundaryFacetChoiceInternal N history m e=d ↔
      ((a.nodeTriangle (N.val.leafNodes.get e.val.1)).triangle.faceOpposite e.val.2.1).closedInterior ⊆
        ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior := by
  constructor
  · rintro rfl
    exact M.coreBoundaryFacetChoice_contains_internal N history m e
  · intro h
    exact ((M.coreBoundaryFacet_existsUnique_internal N history m e).choose_spec.2 d h).symm

noncomputable def PlaneNVBMeshV2.coreBoundaryFacetFiberInternal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length) (d : Fin 3) : Type :=
  {e : M.coreBoundaryDirectedFacetIndexInternal N history m //
    M.coreBoundaryFacetChoiceInternal N history m e = d}

theorem PlaneNVBMeshV2.mem_coreBoundaryFacetFiberInternal_iff
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length) (d : Fin 3)
    (e : M.coreBoundaryDirectedFacetIndexInternal N history m) :
    (∃ z : M.coreBoundaryFacetFiberInternal N history m d, z.val=e) ↔
      ((a.nodeTriangle (N.val.leafNodes.get e.val.1)).triangle.faceOpposite e.val.2.1).closedInterior ⊆
        ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior := by
  constructor
  · rintro ⟨z,rfl⟩
    exact (M.coreBoundaryFacetChoice_eq_iff_internal N history m z.val d).mp z.property
  · intro h
    exact ⟨⟨e,(M.coreBoundaryFacetChoice_eq_iff_internal N history m e d).mpr h⟩,rfl⟩

noncomputable instance PlaneNVBMeshV2.instFintypeCoreBoundaryFacetFiberInternal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length) (d : Fin 3) :
    Fintype (M.coreBoundaryFacetFiberInternal N history m d) := by
  classical
  change Fintype {e : M.coreBoundaryDirectedFacetIndexInternal N history m //
    M.coreBoundaryFacetChoiceInternal N history m e = d}
  infer_instance

theorem PlaneNVBMeshV2.coreBoundaryFacetFiber_energy_le_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length) (d : Fin 3)
    (g : Lp ℝ 2 ((μH[1]).restrict
      ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior)) :
    let E := M.coreBoundaryFacetFiberInternal N history m d
    let fine := fun z : E => a.nodeTriangle (N.val.leafNodes.get z.val.val.1)
    let facet := fun z : E => z.val.val.2.1
    let hface : ∀ z : E,
      ((fine z).triangle.faceOpposite (facet z)).closedInterior ⊆
        ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior :=
      fun z => by
        simpa only [z.property] using
          M.coreBoundaryFacetChoice_contains_internal N history m z.val
    (∑ z : E,
      ‖planeNVBSearchCellRestrictLpInternal
        (Measure.restrict_mono_set (μH[1]) (hface z)) ℝ g‖ ^ 2) ≤ ‖g‖ ^ 2 := by
  intro E fine facet hface
  have hdisj : Pairwise fun z w : E =>
      Disjoint
        (((fine z).triangle.faceOpposite (facet z)).closedInterior \
          {((fine z).triangle.faceOpposite (facet z)).points 0,
           ((fine z).triangle.faceOpposite (facet z)).points 1})
        (((fine w).triangle.faceOpposite (facet w)).closedInterior \
          {((fine w).triangle.faceOpposite (facet w)).points 0,
           ((fine w).triangle.faceOpposite (facet w)).points 1}) := by
    intro z w hzw
    have hne : z.val ≠ w.val := fun h => hzw (Subtype.ext h)
    have h : Disjoint (N.directedFacetOpenEdgeInternal z.val.val)
        (N.directedFacetOpenEdgeInternal w.val.val) :=
      (M.coreBoundaryDirectedFacet_openEdges_disjoint_internal N history m) hne
    simpa only [fine, facet,
      TwoDimNVBTriangle.facet_closedSdiffEndpoints_eq_openEdge_internal,
      PlaneNVBMeshV2.directedFacetOpenEdgeInternal] using h
  exact planeNVBCoreFacet_physicalSubface_energy_le_internal
    (a.nodeTriangle (M.val.leafNodes.get m)) d fine facet hface hdisj g

end SpaceTimeOptimality.Optimality

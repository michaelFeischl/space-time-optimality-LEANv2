module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellWeakGradientInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineGradientInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeNoninternalAncestorV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAncestorCellV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedTimeFELiftInternal

/-! A spatial search node that was not bisected on a fine time slab lies in
one fine FE cell. The projected gradient error then vanishes on that slab. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.searchCellGradient_projector_fixes_of_noninternal_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) (n : PlaneNVBNode r)
    (h : ¬PlaneNVBTree.isInternalAt (M.val.refinement n.root) n.path)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
    let G := SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val
    (a.nodeTriangle n).searchGradientProjectorInternal p.val (R G)=R G := by
  intro R G
  obtain ⟨m,hm,hr,hpre⟩ := PlaneNVBNode.ancestor_leaf_of_not_internalAt ⟨n.root,[]⟩ (M.val.refinement n.root) n.path h
  have hleaf : m∈M.val.leafNodes := List.mem_flatMap.mpr ⟨n.root,by simp,hm⟩
  have hsub := a.cell_subset_of_path_prefix m n hr (by simpa only [List.nil_append] using hpre)
  let q := M.cellPolynomialLinear_internal p m hleaf u
  have hM := M.searchCellGradient_eq_polynomial_internal p m hleaf u
  let μ := volume.restrict (a.nodeTriangle n).triangle.closedInterior
  let ν := volume.restrict (a.nodeTriangle m).triangle.closedInterior
  have hν : μ≤ν := Measure.restrict_mono_set volume hsub
  let grad : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := G
  have hgerm : ⇑grad=ᵐ[ν] TwoDimNVBTriangle.searchCellGradientValueInternal q.val := by
    apply (planeNVBSearchCellRestrictLp_ae_internal (a.searchCellMeasure_le_domain_internal m) grad).symm.trans
    change ⇑(planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal m) NVBPlane
      (SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val))=ᵐ[ν] _
    rw [hM]
    exact ((a.nodeTriangle m).searchCellGradientValue_memLp_internal q.val).coeFn_toLp
  apply Submodule.starProjection_eq_self_iff.mpr
  refine ⟨q,?_⟩
  apply Lp.ext
  apply ((a.nodeTriangle n).searchCellGradientValue_memLp_internal q.val).coeFn_toLp.trans
  exact (hgerm.filter_mono (ae_mono hν)).symm.trans (planeNVBSearchCellRestrictLp_ae_internal _ G).symm

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : PlaneNVBNode r)

theorem planeNVBSearchCellFineGradient_projected_of_noninternal_internal
    (h : ¬PlaneNVBTree.isInternalAt ((M i).val.refinement n.root) n.path) :
    let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
    let G := planeNVBSearchCellFineGradientInternal I M j p x hx f
    ∀ᵐ t ∂volume.restrict (I.slab i),
      (a.nodeTriangle n).searchGradientProjectorInternal p.val (R (G t))=R (G t) := by
  intro R G
  let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
  have he := (planeNVBProjectedTimeFELift_spec_internal I M j p x hx f i).2.1
  filter_upwards [planeNVBSearchCellFineGradient_ae_internal I M j p x hx f i] with t ht
  rw [ht,← he t]
  exact (M i).searchCellGradient_projector_fixes_of_noninternal_internal p n h (PolynomialModule.eval t W)

end SpaceTimeOptimality.Optimality

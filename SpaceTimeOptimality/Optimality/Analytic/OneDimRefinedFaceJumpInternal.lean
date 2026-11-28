module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERefinedCellPolynomialInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauFaceJumpOnSlabInternal

/-! A coarse finite element has unchanged signed jumps at the inherited
spatial faces and zero jump at every newly introduced interior face. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {P U : OneDimForestMesh domain roots}

private theorem left_leaf_in_parent (href : P.Refines U)
    (L : {c : SpatialInterval // c ∈ U.cells}) (T : {c : SpatialInterval // c ∈ P.cells})
    {x : ℝ} (hL : L.val.right = x) (hlo : T.val.left < x) (hhi : x ≤ T.val.right) :
    L.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell := by
  obtain ⟨y,hly,hyx⟩ := exists_between (max_lt (hL ▸ L.val.left_lt_right) hlo)
  exact OneDimForestMesh.subset_of_refines_overlap_internal href L T
    ⟨(le_max_left _ _).trans_lt hly, hL ▸ hyx⟩ ⟨(le_max_right _ _).trans_lt hly,hyx.trans_le hhi⟩

private theorem right_leaf_in_parent (href : P.Refines U)
    (R : {c : SpatialInterval // c ∈ U.cells}) (T : {c : SpatialInterval // c ∈ P.cells})
    {x : ℝ} (hR : R.val.left = x) (hlo : T.val.left ≤ x) (hhi : x < T.val.right) :
    R.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell := by
  obtain ⟨y,hxy,hyr⟩ := exists_between (lt_min (hR ▸ R.val.left_lt_right) hhi)
  exact OneDimForestMesh.subset_of_refines_overlap_internal href R T
    ⟨hR ▸ hxy, hyr.trans_le (min_le_left _ _)⟩ ⟨hlo.trans_lt hxy,hyr.trans_le (min_le_right _ _)⟩

/-- On a spatial refinement every fine signed jump of a fixed coarse FE
function is exactly its old signed jump at an inherited face and zero on
each new face. The result uses the actual two-sided trace functional. -/
theorem oneDimFEFaceJump_refined_internal (p : {q : ℕ // 1 ≤ q}) (href : P.Refines U)
    (u : SpatialH10 ⟨1,by decide⟩ domain.openDomain) (hu : u ∈ oneDimConformingFESpace domain roots p P)
    (x : {v : ℝ // v ∈ U.interiorFaceCoordinates}) :
    letI := Classical.propDecidable
    let uP : oneDimConformingFESpaceSubmodule domain roots p P :=
      ⟨u,by rwa [← SetLike.mem_coe,oneDimConformingFESpaceSubmodule_coe]⟩
    let uU : oneDimConformingFESpaceSubmodule domain roots p U :=
      ⟨u,by rw [← SetLike.mem_coe,oneDimConformingFESpaceSubmodule_coe]; exact oneDimConformingFESpace_subset_of_refines p href hu⟩
    oneDimFEFaceJumpContinuousLinearInternal domain roots p U x uU =
      if hx : x.val ∈ P.interiorFaceCoordinates then
        oneDimFEFaceJumpContinuousLinearInternal domain roots p P ⟨x.val,hx⟩ uP else 0 := by
  classical
  intro uP uU
  obtain ⟨⟨l,r⟩,⟨hl,hr,hlx,hrx⟩,_⟩ := (oneDimInteriorFace_owner_existsUnique domain roots U x.val).mp x.property
  let L : {v : SpatialInterval // v ∈ U.cells} := ⟨l,hl⟩
  let R : {v : SpatialInterval // v ∈ U.cells} := ⟨r,hr⟩
  rw [oneDimFEFaceJumpContinuousLinearInternal_apply domain roots p U x uU L R hlx hrx]
  have hpoly (J : {v : SpatialInterval // v ∈ U.cells}) (T : {v : SpatialInterval // v ∈ P.cells})
      (hs : J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell) :
      oneDimFECellPolynomialLinearInternal domain roots p U J uU =
        oneDimFECellPolynomialLinearInternal domain roots p P T uP :=
    oneDimFECellPolynomial_refined_internal p href u hu J T hs
  split
  next hx =>
    obtain ⟨⟨s,t⟩,⟨hs,ht,hsx,htx⟩,_⟩ := (oneDimInteriorFace_owner_existsUnique domain roots P x.val).mp hx
    let S : {v : SpatialInterval // v ∈ P.cells} := ⟨s,hs⟩
    let T : {v : SpatialInterval // v ∈ P.cells} := ⟨t,ht⟩
    rw [oneDimFEFaceJumpContinuousLinearInternal_apply domain roots p P ⟨x.val,hx⟩ uP S T hsx htx,
      hpoly L S (left_leaf_in_parent href L S hlx (hsx ▸ s.left_lt_right) hsx.ge),
      hpoly R T (right_leaf_in_parent href R T hrx htx.le (htx ▸ t.left_lt_right))]
  next hnew =>
    obtain ⟨s,hs,hls⟩ := href l hl
    let S : {v : SpatialInterval // v ∈ P.cells} := ⟨s,hs⟩
    have h := (l.oneDimClosedCell_subset_iff_endpoints s).mp hls
    have hxS : x.val < s.right := by
      apply lt_of_le_of_ne (hlx ▸ h.2)
      intro he
      apply hnew
      have hΩ : domain.left < x.val ∧ x.val < domain.right := (Finset.mem_filter.mp x.property).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr ⟨s,List.mem_toFinset.mpr hs,he.symm⟩,hΩ⟩
    rw [hpoly L S hls, hpoly R S (right_leaf_in_parent href R S hrx
      (h.1.trans (hlx ▸ l.left_lt_right.le)) hxS),sub_self]

end SpaceTimeOptimality.Optimality

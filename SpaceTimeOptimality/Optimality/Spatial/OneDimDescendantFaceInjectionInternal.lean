module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellInteriorFaceIffGlobal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellContainment

/-! In a fixed old interval cell each inherited interior face contributes
at most once when summing over the fine descendants of that cell. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
  (P U : OneDimForestMesh domain roots) (T : {v : SpatialInterval // v ∈ P.cells})

theorem oldFace_iff_endpoint_of_contained_internal
    (J : {v : SpatialInterval // v ∈ U.cells}) (hJ : J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell)
    {x : ℝ} (hf : x ∈ U.cellInteriorFaceCoordinates J) (hold : x ∈ P.interiorFaceCoordinates) :
    x = T.val.left ∨ x = T.val.right := by
  obtain ⟨_,hx⟩ := (oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots U J x).mp hf
  have hends := (J.val.oneDimClosedCell_subset_iff_endpoints _).mp hJ
  have hxJ : x ∈ Icc J.val.left J.val.right := by
    rcases hx with he | he
    · rw [he]; exact left_mem_Icc.mpr J.val.left_lt_right.le
    · rw [he]; exact right_mem_Icc.mpr J.val.left_lt_right.le
  have hxT := Icc_subset_Icc hends.1 hends.2 hxJ
  obtain ⟨⟨L,R⟩,⟨hL,_,hLx,_⟩,_⟩ := (oneDimInteriorFace_owner_existsUnique domain roots P x).mp hold
  by_cases he : T.val = L
  · exact Or.inr ((congrArg SpatialInterval.right he).trans hLx).symm
  · have hxl : x ∈ Icc L.left L.right := hLx ▸ right_mem_Icc.mpr L.left_lt_right.le
    rcases P.cells_intersection_endpoint T.val L T.property hL he x hxT hxl with h|h
    · exact Or.inr h.2
    · exact Or.inl (h.2.trans h.1)

/-- The inherited faces on all fine descendants of one coarse cell are
injected into that coarse cell's eligible faces by their physical coordinate.
Interior faces newly created inside the old cell are excluded from the domain. -/
@[expose] noncomputable def OneDimForestMesh.descendantInheritedFaceEmbedding_internal :
    (Σ J : {v : SpatialInterval // v ∈ U.cells ∧ v.oneDimClosedCell ⊆ T.val.oneDimClosedCell},
      {x : ℝ // x ∈ U.cellInteriorFaceCoordinates ⟨J.val,J.property.1⟩ ∧ x ∈ P.interiorFaceCoordinates}) ↪
      {x : ℝ // x ∈ P.cellInteriorFaceCoordinates T} := by
  let g := fun z : (Σ J : {v : SpatialInterval // v ∈ U.cells ∧ v.oneDimClosedCell ⊆ T.val.oneDimClosedCell},
      {x : ℝ // x ∈ U.cellInteriorFaceCoordinates ⟨J.val,J.property.1⟩ ∧ x ∈ P.interiorFaceCoordinates}) =>
    (⟨z.2.val,(oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots P T _).mpr
      ⟨z.2.property.2,oldFace_iff_endpoint_of_contained_internal P U T ⟨_,z.1.property.1⟩ z.1.property.2
        z.2.property.1 z.2.property.2⟩⟩ : {x : ℝ // x ∈ P.cellInteriorFaceCoordinates T})
  refine ⟨g,?_⟩
  rintro ⟨J,x⟩ ⟨K,y⟩ he
  have hxy : x.val = y.val := congrArg Subtype.val he
  have hJ := (oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots U ⟨J.val,J.property.1⟩ _).mp x.property.1
  have hK := (oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots U ⟨K.val,K.property.1⟩ _).mp y.property.1
  have hT := oldFace_iff_endpoint_of_contained_internal P U T ⟨_,J.property.1⟩ J.property.2 x.property.1 x.property.2
  have hJin := (J.val.oneDimClosedCell_subset_iff_endpoints _).mp J.property.2
  have hKin := (K.val.oneDimClosedCell_subset_iff_endpoints _).mp K.property.2
  have hsides : (J.val.left = x.val ∧ K.val.left = x.val) ∨
      (J.val.right = x.val ∧ K.val.right = x.val) := by
    rcases hT with h|h
    · left
      constructor
      · rcases hJ.2 with hj|hj
        · exact hj.symm
        · linarith [J.val.left_lt_right,hJin.1]
      · rcases hK.2 with hk|hk
        · exact hk.symm.trans hxy.symm
        · linarith [K.val.left_lt_right,hKin.1]
    · right
      constructor
      · rcases hJ.2 with hj|hj
        · linarith [J.val.left_lt_right,hJin.2]
        · exact hj.symm
      · rcases hK.2 with hk|hk
        · linarith [K.val.left_lt_right,hKin.2]
        · exact hk.symm.trans hxy.symm
  obtain ⟨⟨L,R⟩,⟨hl,hr,hlx,hrx⟩,hu⟩ := (oneDimInteriorFace_owner_existsUnique domain roots U x.val).mp hJ.1
  have hJK : J = K := by
    apply Subtype.ext
    rcases hsides with ⟨hj,hk⟩ | ⟨hj,hk⟩
    · exact congrArg Prod.snd ((hu (L,J.val) ⟨hl,J.property.1,hlx,hj⟩).trans
        (hu (L,K.val) ⟨hl,K.property.1,hlx,hk⟩).symm)
    · exact congrArg Prod.fst ((hu (J.val,R) ⟨J.property.1,hr,hj,hrx⟩).trans
        (hu (K.val,R) ⟨K.property.1,hr,hk,hrx⟩).symm)
  subst K
  exact congrArg (Sigma.mk J) (Subtype.ext hxy)

theorem OneDimForestMesh.descendantInheritedFaceEmbedding_internal_val
    (z : Σ J : {v : SpatialInterval // v ∈ U.cells ∧ v.oneDimClosedCell ⊆ T.val.oneDimClosedCell},
      {x : ℝ // x ∈ U.cellInteriorFaceCoordinates ⟨J.val,J.property.1⟩ ∧ x ∈ P.interiorFaceCoordinates}) :
    ((P.descendantInheritedFaceEmbedding_internal U T) z).val = z.2.val := by
  unfold descendantInheritedFaceEmbedding_internal
  rfl

end SpaceTimeOptimality.Optimality
